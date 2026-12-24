module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace SevenRows

abbrev Edge := ℤ × ℤ
abbrev Chain := List Edge

def run : Chain → ℤ
  | [] => 0
  | a :: t => a.1 + run t

def rise : Chain → ℤ
  | [] => 0
  | a :: t => a.2 + rise t

/-- Ordered sum of pairwise determinants, positive for clockwise quarter chains. -/
def wedges : Chain → ℤ
  | [] => 0
  | a :: t => a.2 * run t - a.1 * rise t + wedges t

/-- Area of the cycle consisting of two chains reflected about the vertical axis. -/
def area (u v : Chain) : ℤ :=
  wedges u + wedges v + rise u * run u + rise v * run v

/-- A sequence of integer vectors ordered by strictly increasing horizontal / vertical
slope in the indicated half-open interval. -/
abbrev Strip (a b : ℤ) (l : Chain) : Prop :=
  (∀ e ∈ l, 0 < e.2 ∧ e.2 ≤ 7 ∧ a * e.2 < e.1 ∧ e.1 ≤ b * e.2) ∧
    l.Pairwise (fun e f ↦ e.1 * f.2 < f.1 * e.2)

/-- The two quarter chains are disjoint so that opposite orientations never
use the very same vector. Parallel vectors of different lengths are allowed. -/
abbrev Allowed (a b : ℤ) (u v : Chain) : Prop :=
  Strip a b u ∧ Strip a b v ∧ ∀ e ∈ u, e ∉ v

abbrev Ordered (l : Chain) : Prop :=
  (∀ e ∈ l, 0 < e.2) ∧ l.Pairwise (fun e f ↦ e.1 * f.2 < f.1 * e.2)

/-- Integer shear, followed by squared length. This also gives the squared length
for the edge in the opposite orientation. -/
def normSq (m : ℤ) (e : Edge) : ℤ := (e.1 + m * e.2) ^ 2 + e.2 ^ 2

private theorem stripGlue {a b c : ℤ} {u v : Chain}
    (hab : a ≤ b) (hbc : b ≤ c) (hu : Strip a b u) (hv : Strip b c v) :
    Strip a c (u ++ v) := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨hy, h7, hl, hr⟩ := hu.1 _ h
      exact ⟨hy, h7, hl, hr.trans (mul_le_mul_of_nonneg_right hbc hy.le)⟩
    · obtain ⟨hy, h7, hl, hr⟩ := hv.1 _ h
      exact ⟨hy, h7, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab hy.le) hl, hr⟩
  · refine List.pairwise_append.mpr ⟨hu.2, hv.2, ?_⟩
    intro e he f hf
    obtain ⟨hey, _, _, hr⟩ := hu.1 _ he
    obtain ⟨hfy, _, hl, _⟩ := hv.1 _ hf
    calc
      _ ≤ b * e.2 * f.2 := mul_le_mul_of_nonneg_right hr hfy.le
      _ = b * f.2 * e.2 := by ring
      _ < _ := mul_lt_mul_of_pos_right hl hey

private theorem glue {a b c : ℤ} {u v s t : Chain}
    (hab : a ≤ b) (hbc : b ≤ c) (h : Allowed a b u v) (g : Allowed b c s t) :
    Allowed a c (u ++ s) (v ++ t) := by
  refine ⟨stripGlue hab hbc h.1 g.1, stripGlue hab hbc h.2.1 g.2.1, ?_⟩
  intro e he hf
  rcases List.mem_append.mp he with hu | hs <;> rcases List.mem_append.mp hf with hv | ht
  · exact h.2.2 _ hu hv
  · exact not_lt_of_ge (h.1.1 _ hu).2.2.2 (g.2.1.1 _ ht).2.2.1
  · exact not_lt_of_ge (h.2.1.1 _ hv).2.2.2 (g.1.1 _ hs).2.2.1
  · exact g.2.2 _ hs ht

private def sh (a : ℤ) (e : Edge) : Edge := (e.1 + a * e.2, e.2)

private theorem stripSh (a : ℤ) {u : Chain} (h : Strip 0 1 u) :
    Strip a (a + 1) (u.map (sh a)) := by
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨hy, h7, hl, hr⟩ := h.1 _ hf
    refine ⟨hy, h7, ?_, ?_⟩ <;> dsimp [sh] <;> linarith only [hl, hr]
  · apply h.2.map (sh a)
    intro e f hlt
    dsimp [sh]
    linarith only [hlt]

private theorem shAllowed (a : ℤ) {u v : Chain} (h : Allowed 0 1 u v) :
    Allowed a (a + 1) (u.map (sh a)) (v.map (sh a)) := by
  refine ⟨stripSh a h.1, stripSh a h.2.1, ?_⟩
  intro e he hf
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  obtain ⟨g, hn, eq⟩ := List.mem_map.mp hf
  have hgf : g = f := by
    apply Prod.ext
    · have hx := congrArg Prod.fst eq
      have hy := congrArg Prod.snd eq
      dsimp [sh] at hx hy
      rw [hy] at hx
      exact add_right_cancel hx
    · have hy := congrArg Prod.snd eq
      exact hy
  exact h.2.2 f hm (hgf ▸ hn)

private def copies (a : ℤ) (u : Chain) : ℕ → Chain
  | 0 => []
  | n + 1 => copies a u n ++ u.map (sh (a + n))

private theorem copiesAllowed (a : ℤ) {u v : Chain} (h : Allowed 0 1 u v) (n : ℕ) :
    Allowed a (a + n) (copies a u n) (copies a v n) := by
  induction n with
  | zero => simp [copies, Allowed, Strip]
  | succ n ih =>
    rw [copies, copies, Nat.cast_succ, ← add_assoc]
    exact glue (by omega) (by omega) ih (shAllowed (a + n) h)

private abbrev Record := ℤ × ℤ × ℤ × ℤ

private def code (u : Chain) : Record := ((u.length : ℤ), rise u, 2 * run u, 6 * wedges u)

private def join (s t : Record) : Record :=
  (s.1 + t.1, s.2.1 + t.2.1, s.2.2.1 + t.2.2.1,
    s.2.2.2 + t.2.2.2 + 3 * (s.2.1 * t.2.2.1 - s.2.2.1 * t.2.1))

private def tile (a n : ℤ) (s : Record) : Record :=
  (n * s.1, n * s.2.1, n * s.2.2.1 + n * s.2.1 * (2 * a + n - 1),
    n * s.2.2.2 + (n ^ 3 - n) * s.2.1 ^ 2)

private theorem runAdd (u v : Chain) : run (u ++ v) = run u + run v := by
  induction u with
  | nil => simp [run]
  | cons e u ih => simp [run, ih, add_assoc]

private theorem riseAdd (u v : Chain) : rise (u ++ v) = rise u + rise v := by
  induction u with
  | nil => simp [rise]
  | cons e u ih => simp [rise, ih, add_assoc]

private theorem wedgesAdd (u v : Chain) :
    wedges (u ++ v) = wedges u + wedges v + rise u * run v - run u * rise v := by
  induction u with
  | nil => simp [wedges, run, rise]
  | cons e u ih =>
    rw [List.cons_append, wedges, runAdd, riseAdd, ih, wedges, rise, run]
    ring

private theorem codeAdd (u v : Chain) : code (u ++ v) = join (code u) (code v) := by
  dsimp [code, join]
  rw [List.length_append, Nat.cast_add, runAdd, riseAdd, wedgesAdd]
  congr 1
  ext <;> ring

private theorem shearCode (a : ℤ) (u : Chain) : code (u.map (sh a)) =
    ((u.length : ℤ), rise u, 2 * (run u + a * rise u), 6 * wedges u) := by
  have all : run (u.map (sh a)) = run u + a * rise u ∧
      rise (u.map (sh a)) = rise u ∧ wedges (u.map (sh a)) = wedges u := by
    induction u with
    | nil => simp [run, rise, wedges]
    | cons e u ih =>
      simp only [List.map_cons, run, rise, wedges, sh, ih.1, ih.2.1, ih.2.2]
      constructor
      · ring
      · exact ⟨trivial, by ring⟩
  rw [code, List.length_map, all.1, all.2.1, all.2.2]

private theorem copiesCode (a : ℤ) (u : Chain) (n : ℕ) :
    code (copies a u n) = tile a n (code u) := by
  induction n with
  | zero => simp [copies, code, tile, run, rise, wedges]
  | succ n ih =>
    rw [copies, codeAdd, ih, shearCode, Nat.cast_succ]
    dsimp [code, join, tile]
    ext <;> ring

private def At (b : ℤ) (s t : Record) : Prop :=
  0 ≤ b ∧ ∃ u v, Allowed 0 b u v ∧ code u = s ∧ code v = t

private theorem start : At 0 (0, 0, 0, 0) (0, 0, 0, 0) := by
  exact ⟨le_rfl, [], [], by decide, by decide, by decide⟩

private theorem extend {a : ℤ} {s t p q : Record}
    (h : At a s t) (g : At 1 p q) (n : ℕ) :
    At (a + n) (join s (tile a n p)) (join t (tile a n q)) := by
  obtain ⟨ha, u, v, hj, hu, hv⟩ := h
  obtain ⟨_, r, w, hk, hr, hw⟩ := g
  refine ⟨by omega, u ++ copies a r n, v ++ copies a w n,
    glue ha (by omega) hj (copiesAllowed a hk n), ?_, ?_⟩
  · rw [codeAdd, copiesCode, hu, hr]
  · rw [codeAdd, copiesCode, hv, hw]

private theorem transport {a b : ℤ} {s t p q : Record}
    (h : At a s t) (hab : a = b) (hsp : s = p) (htq : t = q) : At b p q := by
  rwa [← hab, ← hsp, ← htq]

private theorem letters0 : At 1 (4, 9, 10, 54) (18, 100, 102, 8550) := by
  refine ⟨by decide, [(1, 3), (1, 2), (2, 3), (1, 1)],
    [(1, 7), (1, 6), (1, 5), (1, 4), (2, 7), (2, 6), (2, 5), (3, 7), (2, 4), (4, 7), (3, 5),
    (4, 6), (5, 7), (3, 4), (4, 5), (5, 6), (6, 7), (2, 2)], ?_, ?_, ?_⟩ <;> decide

private theorem bound0 (k : ℕ) : At (2028 * (k : ℤ))
    (8112 * k, 18252 * k, 37015056 * k ^ 2 + 2028 * k, 675598802112 * k ^ 3 - 54756 * k)
    (36504 * k, 202800 * k, 411278400 * k ^ 2 + 4056 * k, 83407259520000 * k ^ 3 - 2940600 * k) := by
  have h := extend start letters0 (2028 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters1 : At 1 (4, 9, 10, 54) (12, 58, 60, 2892) := by
  refine ⟨by decide, [(1, 3), (1, 2), (2, 3), (1, 1)],
    [(1, 6), (1, 5), (1, 4), (2, 6), (2, 5), (2, 4), (3, 5), (4, 6), (3, 4), (4, 5), (5, 6),
    (2, 2)], ?_, ?_, ?_⟩ <;> decide

private theorem bound1 (k : ℕ) : At (2970 * (k : ℤ))
    (11880 * k, 26730 * k, 79388100 * k ^ 2 + 2970 * k, 2122043913000 * k ^ 3 - 80190 * k)
    (47808 * k, 257436 * k, 684349128 * k ^ 2 + 5940 * k, 184943627579232 * k ^ 3 + 481414752 * k ^ 2 - 3385224 * k) := by
  have h := extend (bound0 k) letters1 (942 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters2 : At 1 (2, 3, 4, 6) (12, 52, 54, 2394) := by
  refine ⟨by decide, [(1, 2), (1, 1)],
    [(1, 6), (1, 5), (1, 4), (1, 3), (2, 5), (2, 4), (3, 5), (2, 3), (3, 4), (4, 5), (5, 6),
    (2, 2)], ?_, ?_, ?_⟩ <;> decide

private theorem bound2 (k : ℕ) : At (3109 * (k : ℤ))
    (12158 * k, 27147 * k, 81923043 * k ^ 2 + 3109 * k, 2226030649641 * k ^ 3 + 7430940 * k ^ 2 - 80607 * k)
    (49476 * k, 264664 * k, 728288140 * k ^ 2 + 6218 * k, 204045913481152 * k ^ 3 + 567313416 * k ^ 2 - 3428314 * k) := by
  have h := extend (bound1 k) letters2 (139 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters3 : At 1 (2, 3, 4, 6) (10, 40, 42, 1266) := by
  refine ⟨by decide, [(1, 2), (1, 1)],
    [(1, 5), (1, 4), (1, 3), (2, 5), (2, 4), (3, 5), (2, 3), (3, 4), (4, 5), (2, 2)], ?_, ?_, ?_⟩ <;> decide

private theorem bound3 (k : ℕ) : At (3275 * (k : ℤ))
    (12490 * k, 27645 * k, 85102275 * k ^ 2 + 3275 * k, 2362598625375 * k ^ 3 + 16305300 * k ^ 2 - 81105 * k)
    (51136 * k, 271304 * k, 770677900 * k ^ 2 + 6550 * k, 223202862927872 * k ^ 3 + 707056200 * k ^ 2 - 3483758 * k) := by
  have h := extend (bound2 k) letters3 (166 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters4 : At 1 (10, 40, 42, 1266) (2, 3, 4, 6) := by
  refine ⟨by decide, [(1, 5), (1, 4), (1, 3), (2, 5), (2, 4), (3, 5), (2, 3), (3, 4), (4, 5), (2, 2)],
    [(1, 2), (1, 1)], ?_, ?_, ?_⟩ <;> decide

private theorem bound4 (k : ℕ) : At (6579 * (k : ℤ))
    (45530 * k, 159805 * k, 1387406915 * k ^ 2 + 9883 * k, 134336425494175 * k ^ 3 - 734132220 * k ^ 2 - 1184641 * k)
    (57744 * k, 281216 * k, 868350748 * k ^ 2 + 9854 * k, 280107698501024 * k ^ 3 + 3201450648 * k ^ 2 - 3493670 * k) := by
  have h := extend (bound3 k) letters4 (3304 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters5 : At 1 (6, 20, 22, 318) (2, 3, 4, 6) := by
  refine ⟨by decide, [(1, 4), (1, 3), (2, 4), (2, 3), (3, 4), (2, 2)],
    [(1, 2), (1, 1)], ?_, ?_, ?_⟩ <;> decide

private theorem bound5 (k : ℕ) : At (7594 * (k : ℤ))
    (51620 * k, 180105 * k, 1675118815 * k ^ 2 + 11913 * k, 188195016259175 * k ^ 3 - 362794470 * k ^ 2 - 1267871 * k)
    (59774 * k, 284261 * k, 911507533 * k ^ 2 + 10869 * k, 308593860875099 * k ^ 3 + 3967737078 * k ^ 2 - 3496715 * k) := by
  have h := extend (bound4 k) letters5 (1015 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters6 : At 1 (6, 18, 20, 270) (1, 1, 2, 0) := by
  refine ⟨by decide, [(1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (2, 2)],
    [(1, 1)], ?_, ?_, ?_⟩ <;> decide

private theorem bound6 (k : ℕ) : At (9420 * (k : ℤ))
    (62576 * k, 212973 * k, 2234334967 * k ^ 2 + 15565 * k, 327147113497019 * k ^ 3 + 435766458 * k ^ 2 - 1366475 * k)
    (61600 * k, 286087 * k, 942575097 * k ^ 2 + 12695 * k, 330100601427913 * k ^ 3 + 5465378454 * k ^ 2 - 3498541 * k) := by
  have h := extend (bound5 k) letters6 (1826 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters7 : At 1 (4, 10, 12, 78) (1, 1, 2, 0) := by
  refine ⟨by decide, [(1, 3), (1, 2), (2, 3), (2, 2)],
    [(1, 1)], ?_, ?_, ?_⟩ <;> decide

private theorem bound7 (k : ℕ) : At (13237 * (k : ℤ))
    (77844 * k, 251143 * k, 3099152657 * k ^ 2 + 23199 * k, 629403044054259 * k ^ 3 + 3530925954 * k ^ 2 - 1450449 * k)
    (65417 * k, 289904 * k, 1029056866 * k ^ 2 + 16512 * k, 393586715275388 * k ^ 3 + 8595990246 * k ^ 2 - 3502358 * k) := by
  have h := extend (bound6 k) letters7 (3817 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters8 : At 1 (2, 4, 6, 12) (1, 1, 2, 0) := by
  refine ⟨by decide, [(1, 2), (2, 2)],
    [(1, 1)], ?_, ?_, ?_⟩ <;> decide

private theorem bound8 (k : ℕ) : At (17673 * (k : ℤ))
    (86716 * k, 268887 * k, 3647619697 * k ^ 2 + 32071 * k, 879056595838691 * k ^ 3 + 8980418874 * k ^ 2 - 1468193 * k)
    (69853 * k, 294340 * k, 1166173626 * k ^ 2 + 20948 * k, 499231410109636 * k ^ 3 + 12234290982 * k ^ 2 - 3506794 * k) := by
  have h := extend (bound7 k) letters8 (4436 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters9 : At 1 (2, 3, 4, 6) (0, 0, 0, 0) := by
  refine ⟨by decide, [(1, 2), (1, 1)],
    [], ?_, ?_, ?_⟩ <;> decide

private theorem bound9 (k : ℕ) : At (19942 * (k : ℤ))
    (91254 * k, 275694 * k, 3903665002 * k ^ 2 + 34340 * k, 1011215450462840 * k ^ 3 + 10155810792 * k ^ 2 - 1475000 * k)
    (69853 * k, 294340 * k, 1166173626 * k ^ 2 + 20948 * k, 499231410109636 * k ^ 3 + 12234290982 * k ^ 2 - 3506794 * k) := by
  have h := extend (bound8 k) letters9 (2269 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

private theorem letters10 : At 1 (1, 1, 2, 0) (0, 0, 0, 0) := by
  refine ⟨by decide, [(1, 1)],
    [], ?_, ?_, ?_⟩ <;> decide

private theorem bound10 (k : ℕ) : At (38588 * (k : ℤ))
    (109900 * k, 294340 * k, 4995015382 * k ^ 2 + 52986 * k, 1701971209222260 * k ^ 3 + 23656670844 * k ^ 2 - 1493646 * k)
    (69853 * k, 294340 * k, 1166173626 * k ^ 2 + 20948 * k, 499231410109636 * k ^ 3 + 12234290982 * k ^ 2 - 3506794 * k) := by
  have h := extend (bound9 k) letters10 (18646 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  apply transport h
  · ring
  · dsimp [join, tile]
    ext <;> ring
  · dsimp [join, tile]
    ext <;> ring

/-- Seven-row family at every positive integral dilation. All coordinates, counts and
the exact area use integer arithmetic. The last estimate is uniform in k. -/
theorem sevenRowFamily (k : ℕ) (hk : 0 < k) :
    ∃ u v : Chain, Allowed 0 (38588 * (k : ℤ)) u v ∧
      2 * (u.length + v.length) = 359506 * k ∧
      rise u = 294340 * (k : ℤ) ∧ rise v = rise u ∧
      3 * area u v = 3820827868588028 * (k : ℤ) ^ 3 +
        50588081253 * (k : ℤ) ^ 2 - 2500220 * (k : ℤ) ∧
      1000000 * area u v < 27411 * (359506 * (k : ℤ)) ^ 3 := by
  obtain ⟨_, u, v, hu, h1, h2⟩ := bound10 k
  simp only [code, Prod.mk.injEq] at h1 h2
  obtain ⟨lu, yu, xu, wu⟩ := h1
  obtain ⟨lv, yv, xv, wv⟩ := h2
  have ar : 3 * area u v = 3820827868588028 * (k : ℤ) ^ 3 +
      50588081253 * (k : ℤ) ^ 2 - 2500220 * (k : ℤ) := by
    rw [area, yu, yv]
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination wu + wv + (883020 * (k : ℤ)) * xu + (883020 * (k : ℤ)) * xv
  refine ⟨u, v, hu, by omega, yu, yv.trans yu.symm, ar, ?_⟩
  have h : (1 : ℤ) ≤ k := by omega
  have h2 : (k : ℤ) ^ 2 ≤ (k : ℤ) ^ 3 := by
    rw [pow_succ (k : ℤ) 2]
    exact le_mul_of_one_le_right (sq_nonneg _) h
  linarith only [h, h2, ar, sq_nonneg (k : ℤ)]

/-- The normalized cubic term, compared to a strict rational cutoff. -/
theorem leadingCoefficient :
    3820827868588028 * (34848147178744662 : ℤ) = 955206967147007 * 3 * 359506 ^ 3 ∧
    955206967147007 * (10000000000 : ℤ) < 274105525 * 34848147178744662 := by decide

private def Lo (a : ℤ) (u : Chain) := ∀ e ∈ u, e.1 ≤ a * e.2
private def Hi (a : ℤ) (u : Chain) := ∀ e ∈ u, a * e.2 < e.1
private def Admits (u v : Chain) := Ordered u ∧ Ordered v ∧ ∀ e ∈ u, e ∉ v

private theorem adj {a : ℤ} {u v : Chain} (hu : Ordered u) (hv : Ordered v)
    (h : Lo a u) (g : Hi a v) : Ordered (u ++ v) := by
  constructor
  · intro e he
    exact (List.mem_append.mp he).elim (hu.1 e) (hv.1 e)
  · refine List.pairwise_append.mpr ⟨hu.2, hv.2, ?_⟩
    intro e he f hf
    calc
      _ ≤ a * e.2 * f.2 := mul_le_mul_of_nonneg_right (h e he) (hv.1 f hf).le
      _ = a * f.2 * e.2 := by ring
      _ < _ := mul_lt_mul_of_pos_right (g f hf) (hu.1 e he)

private theorem combine {a : ℤ} {u v s t : Chain}
    (h : Admits u v) (g : Admits s t) (hu : Lo a u) (hv : Lo a v)
    (hs : Hi a s) (ht : Hi a t) : Admits (u ++ s) (v ++ t) := by
  refine ⟨adj h.1 g.1 hu hs, adj h.2.1 g.2.1 hv ht, ?_⟩
  intro e he hf
  rcases List.mem_append.mp he with h1 | h1 <;> rcases List.mem_append.mp hf with h2 | h2
  · exact h.2.2 _ h1 h2
  · exact not_lt_of_ge (hu _ h1) (ht _ h2)
  · exact not_lt_of_ge (hv _ h2) (hs _ h1)
  · exact g.2.2 _ h1 h2

private def refE (e : Edge) : Edge := (-e.1, e.2)

private def mirror (u : Chain) : Chain := (u.map refE).reverse

private def both (u : Chain) : Chain := mirror u ++ u

private theorem mirrorOK {u : Chain} (h : Ordered u) : Ordered (mirror u) := by
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    exact h.1 f hf
  · rw [mirror, List.pairwise_reverse]
    apply h.2.map refE
    intro e f hlt
    dsimp [refE]
    linarith only [hlt]

private theorem mirrorLo {u : Chain} (h : Hi 0 u) : Lo 0 (mirror u) := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
  dsimp [refE]
  linarith only [h f hf]

private theorem doubleOK {a : ℤ} {u v : Chain} (h : Allowed 0 a u v) :
    Admits (both u) (both v) := by
  have hu : Ordered u := ⟨fun e he ↦ (h.1.1 e he).1, h.1.2⟩
  have hv : Ordered v := ⟨fun e he ↦ (h.2.1.1 e he).1, h.2.1.2⟩
  have pu : Hi 0 u := fun e he ↦ (h.1.1 _ he).2.2.1
  have pv : Hi 0 v := fun e he ↦ (h.2.1.1 _ he).2.2.1
  refine combine ⟨mirrorOK hu, mirrorOK hv, ?_⟩ ⟨hu, hv, h.2.2⟩
    (mirrorLo pu) (mirrorLo pv) pu pv
  intro e he hf
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
  obtain ⟨g, hn, eq⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
  have hgf : g = f := by
    have hy := congrArg Prod.snd eq
    exact Prod.ext (neg_injective (congrArg Prod.fst eq)) hy
  exact h.2.2 f hm (hgf ▸ hn)

private theorem doubleLo {a : ℤ} {u : Chain} (ha : 0 ≤ a) (h : Strip 0 a u) :
    Lo a (both u) := by
  intro e he
  rcases List.mem_append.mp he with hm | hu
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
    obtain ⟨hy, _, hl, _⟩ := h.1 _ hf
    dsimp [refE]
    linarith only [hl, mul_nonneg ha hy.le]
  · exact (h.1 _ hu).2.2.2

private theorem mirrorCode (u : Chain) :
    run (mirror u) = -run u ∧ rise (mirror u) = rise u ∧ wedges (mirror u) = wedges u := by
  induction u with
  | nil => simp [mirror, run, rise, wedges]
  | cons e u ih =>
    have step : mirror (e :: u) = mirror u ++ [refE e] := by simp [mirror]
    rw [step, runAdd, riseAdd, wedgesAdd, ih.1, ih.2.1, ih.2.2]
    simp only [run, rise, wedges, refE]
    refine ⟨by ring, by ring, by ring⟩

private theorem bothCode (u : Chain) :
    run (both u) = 0 ∧ rise (both u) = 2 * rise u ∧
    wedges (both u) = 2 * (wedges u + run u * rise u) ∧
    (both u).length = 2 * u.length := by
  obtain ⟨hx, hy, hw⟩ := mirrorCode u
  rw [both, runAdd, riseAdd, wedgesAdd, hx, hy, hw]
  refine ⟨by ring, by ring, by ring, ?_⟩
  simp [mirror, two_mul]

private theorem padding (a : ℤ) (r : ℕ) (hr : 2 ≤ r) :
    ∃ s t, Admits s t ∧ Hi a s ∧ Hi a t ∧
      s.length = r ∧ t.length = 1 ∧ rise s = r ∧ rise t = (r : ℤ) ∧
      run s = run t ∧ 2 * run s = (r : ℤ) * (2 * a + r + 1) ∧
      6 * wedges s = (r : ℤ)^3 - r ∧ wedges t = 0 := by
  let s := copies a [(1,1)] r
  let t : Chain := [(run s, r)]
  have basic : Allowed 0 1 [(1,1)] [] := by decide
  have ok : Strip a (a+r) s := (copiesAllowed a basic r).1
  have ys : ∀ e ∈ s, e.2 = 1 := by
    dsimp [s]
    clear ok t s hr
    induction r with
    | zero => simp [copies]
    | succ i ih =>
      rw [copies]
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact ih e h
      · simp [sh] at h
        exact congrArg Prod.snd h
  have data := copiesCode a [(1,1)] r
  change code s = tile a r (1,1,2,0) at data
  simp only [tile, code, Prod.mk.injEq] at data
  obtain ⟨cnt, hy, hx, hw⟩ := data
  have hx' : 2 * run s = (r : ℤ) * (2 * a + r + 1) := by rw [hx]; ring
  have rp : (0 : ℤ) < r := by omega
  have ct : a * (r : ℤ) < run s := by linarith only [hx', sq_nonneg (r : ℤ), rp]
  have vt : Ordered t := by
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro e he
    simp [t] at he
    rw [he]
    exact rp
  have dt : Hi a t := by simpa [Hi, t] using ct
  refine ⟨s, t, ⟨⟨fun e he ↦ (ok.1 e he).1, ok.2⟩, vt, ?_⟩,
    fun e he ↦ (ok.1 e he).2.2.1, dt, by omega, rfl, by simpa using hy,
    by simp [t, rise], by simp [t, run], hx', by rw [hw]; ring, by simp [t, run, rise, wedges]⟩
  intro e he he'
  have he1 := ys e he
  simp [t] at he'
  rw [he'] at he1
  dsimp at he1
  omega

private theorem boundX (u : Chain) : ∃ b : ℤ, 0 ≤ b ∧ ∀ e ∈ u, -b ≤ e.1 ∧ e.1 ≤ b := by
  induction u with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a u ih =>
    obtain ⟨b, hb, hi⟩ := ih
    refine ⟨max b (max a.1 (-a.1)), by omega, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hm
    · omega
    · obtain ⟨hl, hr⟩ := hi e hm
      omega

private theorem normLt {b : ℤ} (hb : 0 ≤ b) {e f : Edge}
    (he : -b ≤ e.1 ∧ e.1 ≤ b) (hf : -b ≤ f.1 ∧ f.1 ≤ b)
    (hey : 0 < e.2) (h : e.2 < f.2 ∨ e.2 = f.2 ∧ e.1 < f.1) :
    normSq (2 * b + 1) e < normSq (2 * b + 1) f := by
  have pm : 0 < 2 * b + 1 := by omega
  have hx : 0 < e.1 + (2 * b + 1) * e.2 := by
    have := le_mul_of_one_le_right pm.le (show 1 ≤ e.2 by omega)
    omega
  have hy : e.2 ≤ f.2 := by omega
  have hxy : e.1 + (2 * b + 1) * e.2 < f.1 + (2 * b + 1) * f.2 := by
    rcases h with h | ⟨eq, lt⟩
    · have hh := mul_le_mul_of_nonneg_left (show e.2 + 1 ≤ f.2 by omega) pm.le
      linarith only [hh, he.2, hf.1]
    · rw [eq]
      exact add_lt_add_left lt _
  unfold normSq
  exact add_lt_add_of_lt_of_le (pow_lt_pow_left₀ hxy hx.le (by decide))
    (pow_le_pow_left₀ hey.le hy _)

private theorem separate {u v : Chain} (h : Admits u v) :
    ∃ m : ℤ, (u ++ v).Pairwise (fun e f ↦ normSq m e ≠ normSq m f) := by
  have nd (l : Chain) (g : Ordered l) : l.Pairwise (· ≠ ·) := by
    apply g.2.imp
    intro x y lt eq
    subst y
    exact lt_irrefl _ lt
  have hn : (u ++ v).Pairwise (· ≠ ·) := by
    refine List.pairwise_append.mpr ⟨nd _ h.1, nd _ h.2.1, ?_⟩
    intro e he f hf eq
    subst f
    exact h.2.2 _ he hf
  obtain ⟨b, hb, hi⟩ := boundX (u ++ v)
  have hy (e : Edge) (he : e ∈ u ++ v) : 0 < e.2 :=
    (List.mem_append.mp he).elim (h.1.1 e) (h.2.1.1 e)
  refine ⟨2 * b + 1, hn.imp_of_mem ?_⟩
  intro e f he hf ne
  have hxy : e.1 ≠ f.1 ∨ e.2 ≠ f.2 := by
    by_contra! hn
    exact ne (Prod.ext hn.1 hn.2)
  by_cases H : e.2 < f.2 ∨ e.2 = f.2 ∧ e.1 < f.1
  · exact (normLt hb (hi _ he) (hi _ hf) (hy _ he) H).ne
  · exact (normLt hb (hi _ hf) (hi _ he) (hy _ hf) (by omega)).ne'

private theorem cubicBound (n k r w : ℤ)
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hub : r ≤ 359507) (hn : n = 359506 * k + r + 1)
    (hw : 6 * w = 4 * (3820827868588028 * k ^ 3 + 50588081253 * k ^ 2 - 2500220 * k) +
      12 * 294340 * k * r * (2 * (38588 * k) + r + 1) + (r ^ 3 - r)) :
    6 * 359506 ^ 3 * w ≤
      4 * 3820827868588028 * n^3 + 359506 * 1000000000000000000 * n^2 := by
  have kr : 0 ≤ k := by omega
  have rr : 0 ≤ r := by omega
  have sr := pow_le_pow_left₀ rr hub 2
  have cr := pow_le_pow_left₀ rr hub 3
  have k1 := pow_le_pow_left₀ (show (0 : ℤ) ≤ 1 by decide) hk 2
  have k2 := mul_le_mul_of_nonneg_left hk kr
  have t1 := mul_le_mul_of_nonneg_left hub (sq_nonneg k)
  have t2 := mul_le_mul_of_nonneg_left sr kr
  have t3 := mul_le_mul_of_nonneg_left hub kr
  have small : 6 * w ≤ 4 * 3820827868588028 * k ^ 3 + 1000000000000000000 * k ^ 2 := by
    linarith only [hw, hk, hr, k1, k2, t1, t2, t3, cr]
  have kn : 359506 * k ≤ n := by omega
  have kn0 : 0 ≤ 359506 * k := by omega
  have l1 := pow_le_pow_left₀ kn0 kn 3
  have l2 := pow_le_pow_left₀ kn0 kn 2
  linarith only [l1, l2, small]

/-- For every sufficiently large order, there are two strictly sorted integer chains
with the same endpoint. The second chain is negated to close the polygon. One
integer shear separates all side lengths. The determinant sum is twice its area. -/
theorem allOrders (n : ℕ) (hn : 359509 ≤ n) :
    ∃ (u v : Chain) (m : ℤ),
      Ordered u ∧ Ordered v ∧ u.length + v.length = n ∧
      run u = run v ∧ rise u = rise v ∧
      (u ++ v).Pairwise (fun e f ↦ normSq m e ≠ normSq m f) ∧
      6 * 359506 ^ 3 * (wedges u + wedges v) ≤ 4 * 3820827868588028 * (n : ℤ)^3 +
        359506 * 1000000000000000000 * (n : ℤ)^2 := by
  let k := (n - 3) / 359506
  let r := (n - 3) % 359506 + 2
  have hk : 0 < k := by dsimp [k]; omega
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hub : r ≤ 359507 := by dsimp [r]; omega
  have hnr : n = 359506 * k + r + 1 := by dsimp [k, r]; omega
  have hkz : (1 : ℤ) ≤ k := by omega
  have hrz : (2 : ℤ) ≤ r := by omega
  have hubz : (r : ℤ) ≤ 359507 := by omega
  have hnz : (n : ℤ) = 359506 * (k : ℤ) + (r : ℤ) + 1 := by omega
  obtain ⟨u, v, h, cnt, yu, yv, ar, _⟩ := sevenRowFamily k hk
  obtain ⟨s, t, p, ps, pt, ls, lt, sy, ty, sx, sx2, sw, tw⟩ :=
    padding (38588 * k) r hr
  have hpos : (0 : ℤ) ≤ 38588 * k := by omega
  have q := combine (doubleOK h) p (doubleLo hpos h.1) (doubleLo hpos h.2.1) ps pt
  obtain ⟨m, hm⟩ := separate q
  obtain ⟨ux, uy, uw, ul⟩ := bothCode u
  obtain ⟨vx, vy, vw, vl⟩ := bothCode v
  refine ⟨both u ++ s, both v ++ t, m, q.1, q.2.1, ?_, ?_, ?_, hm, ?_⟩
  · rw [List.length_append, List.length_append, ul, vl, ls, lt]
    clear * - cnt hnr
    omega
  · rw [runAdd, runAdd, ux, vx, sx]
  · rw [riseAdd, riseAdd, uy, vy, yv, sy, ty]
  · apply cubicBound (n : ℤ) (k : ℤ) (r : ℤ) _ hkz hrz hubz hnz
    rw [wedgesAdd, wedgesAdd, ux, vx, uy, vy, uw, vw, tw, ← sx]
    unfold area at ar
    rw [yv, yu] at ar ⊢
    linear_combination 4 * ar + sw + (12 * 294340 * (k : ℤ)) * sx2


/-- A closed integer boundary, with every vertex other than the ends of each edge
strictly to its right. For an edge e, a is a nonempty proper prefix of the other
edges read around the boundary starting just after e. -/
def StrictBoundary (l : Chain) : Prop :=
  3 ≤ l.length ∧ run l = 0 ∧ rise l = 0 ∧
    ∀ (p q : Chain) (e : Edge), l = p ++ e :: q →
      ∀ a b : Chain, q ++ p = a ++ b → a ≠ [] → b ≠ [] →
        e.1 * rise a < e.2 * run a

/-- Twice the clockwise signed shoelace area, starting at (x,y) and closing at the
origin. Each summand is the determinant of the next vertex and the current one. -/
def shoelace (x y : ℤ) : Chain → ℤ
  | [] => 0
  | e :: l =>
    (x + e.1) * y - (y + e.2) * x + shoelace (x + e.1) (y + e.2) l

private def turn (e f : Edge) : ℤ := e.2 * f.1 - e.1 * f.2

private def proj (e : Edge) (l : Chain) : ℤ := e.2 * run l - e.1 * rise l

private theorem projAdd (e : Edge) (l t : Chain) :
    proj e (l ++ t) = proj e l + proj e t := by
  simp only [proj, runAdd, riseAdd]
  ring

private theorem projCons (e f : Edge) (l : Chain) :
    proj e (f :: l) = turn e f + proj e l := by
  simp only [proj, turn, run, rise]
  ring

private theorem positive {e : Edge} {l : Chain} (hne : l ≠ [])
    (h : ∀ f ∈ l, 0 < turn e f) : 0 < proj e l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [projCons]
    have ha := h a List.mem_cons_self
    by_cases he : l = []
    · simpa [he, proj, run, rise] using ha
    · exact add_pos ha (ih he fun f hf ↦ h f (List.mem_cons_of_mem _ hf))

private theorem negative {e : Edge} {l : Chain} (hne : l ≠ [])
    (h : ∀ f ∈ l, turn e f < 0) : proj e l < 0 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [projCons]
    have ha := h a List.mem_cons_self
    by_cases he : l = []
    · simpa [he, proj, run, rise] using ha
    · exact add_neg ha (ih he fun f hf ↦ h f (List.mem_cons_of_mem _ hf))

private def opp (e : Edge) : Edge := (-e.1, -e.2)

private def signOrder (e : Edge) (l : Chain) :=
  l.Pairwise (fun f g ↦ 0 < turn e f ∨ turn e g < 0)

private def half (u v : Chain) : Prop :=
  ∀ (p q : Chain) (e : Edge), u = p ++ e :: q → signOrder e (q ++ v ++ p)

private theorem slopes {e f g : Edge}
    (he : 0 < e.2) (hf : 0 < f.2) (hg : 0 < g.2)
    (hfg : f.1 * g.2 < g.1 * f.2) : 0 < turn e (opp f) ∨ turn e (opp g) < 0 := by
  by_cases h : e.2 * f.1 < e.1 * f.2
  · left
    dsimp [turn, opp]
    linarith only [h]
  · right
    have h' := mul_lt_mul_of_pos_left hfg he
    have h'' := mul_le_mul_of_nonneg_right (le_of_not_gt h) hg.le
    apply (mul_lt_mul_iff_left₀ hf).mp
    dsimp [turn, opp]
    linarith only [h', h'']

private theorem halfUp {u v : Chain} (hu : Ordered u) (hv : Ordered v) :
    half u (v.map opp) := by
  intro p q e he
  subst u
  have hy := hu.1 e (by simp)
  have hpair := List.pairwise_append.mp hu.2
  have pos (f : Edge) (hf : f ∈ q) : 0 < turn e f := by
    have ht := (List.pairwise_cons.mp hpair.2.1).1 _ hf
    unfold turn
    linarith only [ht]
  have neg (f : Edge) (hf : f ∈ p) : turn e f < 0 := by
    have ht := hpair.2.2 _ hf e List.mem_cons_self
    unfold turn
    linarith only [ht]
  have middle : signOrder e (v.map opp) := by
    unfold signOrder
    rw [List.pairwise_map]
    exact hv.2.imp_of_mem fun {f g} hf hg hfg ↦ slopes hy (hv.1 _ hf) (hv.1 _ hg) hfg
  let rel := fun f g ↦ 0 < turn e f ∨ turn e g < 0
  have any (l : Chain) (h : ∀ f ∈ l, ∀ g ∈ l, rel f g) : l.Pairwise rel := by
    induction l with
    | nil => exact .nil
    | cons f l ih =>
      rw [List.pairwise_cons]
      exact ⟨fun g hg ↦ h f List.mem_cons_self _ (List.mem_cons_of_mem _ hg),
        ih (fun x hx y hy' ↦ h _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy'))⟩
  refine List.pairwise_append.mpr ⟨?_, any p (fun _ _ g hg ↦ Or.inr (neg g hg)),
    fun _ _ g hg ↦ Or.inr (neg g hg)⟩
  exact List.pairwise_append.mpr ⟨any q (fun f hf _ _ ↦ Or.inl (pos f hf)), middle,
    fun f hf _ _ ↦ Or.inl (pos f hf)⟩

private theorem halfDown {u v : Chain} (hu : Ordered u) (hv : Ordered v) :
    half (v.map opp) u := by
  intro p q e he
  obtain ⟨s, t, hst, rfl, ht⟩ := List.map_eq_append_iff.mp he
  obtain ⟨f, r, ht', rfl, rfl⟩ := List.map_eq_cons_iff.mp ht
  have H := halfUp hv hu s r f (by rw [hst, ht'])
  have hn : (u.map opp).map opp = u := by
    clear hu H
    induction u with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons]
      have hz : opp (opp a) = a := by simp [opp]
      rw [hz, ih]
  have hm : signOrder (opp f) (((r ++ u.map opp) ++ s).map opp) := by
    unfold signOrder
    apply H.map opp
    intro a b hg
    simpa [turn, opp] using hg
  rwa [List.map_append, List.map_append, hn] at hm

private theorem rotated {u v : Chain} (hu : half u v) (hv : half v u)
    {p q : Chain} {e : Edge} (he : u ++ v = p ++ e :: q) : signOrder e (q ++ p) := by
  rcases List.append_eq_append_iff.mp he with ⟨r, rfl, h⟩ | ⟨r, h, h'⟩
  · rw [← List.append_assoc]
    exact hv r q e h
  · rcases List.cons_eq_append_iff.mp h' with ⟨rfl, hv'⟩ | ⟨t, rfl, rfl⟩
    · rw [List.append_nil] at h
      subst u
      simpa using hv [] q e hv'
    · exact hu p t e h

private theorem support {l : Chain} {p q : Chain} {e : Edge}
    (hx : run l = 0) (hy : rise l = 0) (he : l = p ++ e :: q)
    (hs : signOrder e (q ++ p))
    (a b : Chain) (hab : q ++ p = a ++ b) (ha : a ≠ []) (hb : b ≠ []) :
    e.1 * rise a < e.2 * run a := by
  have total : proj e a + proj e b = 0 := by
    rw [← projAdd, ← hab, projAdd]
    have hz : proj e l = 0 := by simp [proj, hx, hy]
    rw [he, projAdd, projCons] at hz
    have hz' : turn e e = 0 := by dsimp [turn]; ring
    linarith only [hz, hz']
  rw [hab] at hs
  suffices 0 < proj e a by exact sub_pos.mp this
  by_cases pos : ∀ f ∈ a, 0 < turn e f
  · exact positive ha pos
  · have neg : ∀ g ∈ b, turn e g < 0 := by
      intro g hg
      by_contra hn
      exact pos (fun f hf ↦ ((List.pairwise_append.mp hs).2.2 f hf g hg).resolve_right hn)
    linarith only [total, negative hb neg]

private theorem boundary {u v : Chain} (hu : Ordered u) (hv : Ordered v)
    (hn : 3 ≤ (u ++ v.map opp).length)
    (hx : run (u ++ v.map opp) = 0) (hy : rise (u ++ v.map opp) = 0) :
    StrictBoundary (u ++ v.map opp) := by
  refine ⟨hn, hx, hy, ?_⟩
  intro p q e he
  exact support hx hy he (rotated (halfUp hu hv) (halfDown hu hv) he)

private theorem orderedSh {l : Chain} (h : Ordered l) (m : ℤ) :
    Ordered (l.map (sh m)) := by
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact h.1 f hf
  · apply h.2.map (sh m)
    intro e f hlt
    dsimp [sh]
    linarith only [hlt]

private theorem oppCode (l : Chain) :
    run (l.map opp) = -run l ∧ rise (l.map opp) = -rise l ∧
    wedges (l.map opp) = wedges l := by
  induction l with
  | nil => simp [run, rise, wedges]
  | cons e l ih =>
    simp only [List.map_cons, run, rise, wedges, opp, ih.1, ih.2.1, ih.2.2]
    exact ⟨by ring, by ring, by ring⟩

private theorem signedCode (u v : Chain) (hx : run u = run v) (hy : rise u = rise v)
    (m : ℤ) :
    let l := u.map (sh m) ++ (v.map (sh m)).map opp
    run l = 0 ∧ rise l = 0 ∧ wedges l = wedges u + wedges v := by
  have hs (l : Chain) : run (l.map (sh m)) = run l + m * rise l ∧
      rise (l.map (sh m)) = rise l ∧ wedges (l.map (sh m)) = wedges l := by
    have hm := shearCode m l
    simp only [code, Prod.mk.injEq] at hm
    exact ⟨by linarith only [hm.2.2.1], hm.2.1, by linarith only [hm.2.2.2]⟩
  obtain ⟨ux, uy, uw⟩ := hs u
  obtain ⟨vx, vy, vw⟩ := hs v
  obtain ⟨tx, ty, tw⟩ := oppCode (v.map (sh m))
  dsimp only
  rw [runAdd, riseAdd, wedgesAdd, ux, uy, uw, tx, ty, tw, vx, vy, vw, hx, hy]
  exact ⟨by ring, by ring, by ring⟩

private def sq (e : Edge) : ℤ := e.1 ^ 2 + e.2 ^ 2

private theorem signedLengths {u v : Chain} {m : ℤ}
    (h : (u ++ v).Pairwise (fun e f ↦ normSq m e ≠ normSq m f)) :
    (u.map (sh m) ++ (v.map (sh m)).map opp).Pairwise (fun e f ↦ sq e ≠ sq f) := by
  have hs (e : Edge) : sq (opp (sh m e)) = normSq m e := by
    dsimp [sq, opp, sh, normSq]
    ring
  obtain ⟨hu, hv, huv⟩ := List.pairwise_append.mp h
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map, List.pairwise_map]
  refine ⟨hu, ?_, ?_⟩
  · apply hv.imp
    intro e f hne
    rw [hs, hs]
    exact hne
  · intro e he f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    rw [hs]
    exact huv a ha b hb

private theorem shoe (x y : ℤ) (l : Chain) :
    shoelace x y l = y * run l - x * rise l + wedges l := by
  induction l generalizing x y with
  | nil => simp [shoelace, run, rise, wedges]
  | cons e l ih =>
    rw [shoelace, ih, run, rise, wedges]
    ring

/-- A strictly convex lattice n-gon with distinct Euclidean side lengths and
an explicit cubic bound for twelve times its area, at every n ≥ 359509. -/
theorem latticePolygons (n : ℕ) (hn : 359509 ≤ n) :
    ∃ p : Chain, p.length = n ∧ StrictBoundary p ∧
      p.Pairwise (fun e f ↦ e.1 ^ 2 + e.2 ^ 2 ≠ f.1 ^ 2 + f.2 ^ 2) ∧
      6 * 359506 ^ 3 * shoelace 0 0 p ≤
        4 * 3820827868588028 * (n : ℤ)^3 + 359506 * 1000000000000000000 * (n : ℤ)^2 := by
  obtain ⟨u, v, m, hu, hv, cnt, hx, hy, dis, b⟩ := allOrders n hn
  let p := u.map (sh m) ++ (v.map (sh m)).map opp
  have hp : p.length = n := by simpa [p] using cnt
  obtain ⟨x, y, w⟩ := signedCode u v hx hy m
  refine ⟨p, hp, boundary (orderedSh hu m) (orderedSh hv m) ?_ x y, signedLengths dis, ?_⟩
  · rw [show (u.map (sh m) ++ (v.map (sh m)).map opp).length = n from hp]
    omega
  · rw [shoe, zero_mul, zero_mul, sub_zero, zero_add, show wedges p = _ from w]
    exact b

/-- Upper limit certificate at accuracy 1/d, with an explicit threshold. The
inequality is cleared of denominators and the shoelace sum is twice the area. -/
theorem eventualUpper (d n : ℕ) (hd : 0 < d) (hn : 1000000 * d ≤ n) :
    ∃ p : Chain, p.length = n ∧ StrictBoundary p ∧
      p.Pairwise (fun e f ↦ e.1 ^ 2 + e.2 ^ 2 ≠ f.1 ^ 2 + f.2 ^ 2) ∧
      34848147178744662 * (d : ℤ) * shoelace 0 0 p <
        2 * (955206967147007 * (d : ℤ) + 34848147178744662) * (n : ℤ)^3 := by
  obtain ⟨p, hp, hstr, hs, b⟩ := latticePolygons n (by omega)
  refine ⟨p, hp, hstr, hs, ?_⟩
  have pd : (0 : ℤ) < d := by omega
  have pn : (0 : ℤ) < n := by omega
  have b' := mul_le_mul_of_nonneg_left b pd.le
  have step := mul_le_mul_of_nonneg_right
    (show 1000000 * (d : ℤ) ≤ (n : ℤ) by omega) (sq_nonneg (n : ℤ))
  linarith only [b', step, pow_pos pn 3]
end SevenRows
