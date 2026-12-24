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

/-- Seven-row family at every positive integral dilation. All coordinates, counts and
the exact area use integer arithmetic. The last estimate is uniform in k. -/
theorem sevenRowFamily (k : ℕ) (hk : 0 < k) :
    ∃ u v : Chain, Allowed 0 (38588 * (k : ℤ)) u v ∧
      2 * (u.length + v.length) = 359506 * k ∧
      rise u = 294340 * (k : ℤ) ∧ rise v = rise u ∧
      3 * area u v = 3820827868588028 * (k : ℤ) ^ 3 +
        50588081253 * (k : ℤ) ^ 2 - 2500220 * (k : ℤ) ∧
      1000000 * area u v < 27411 * (359506 * (k : ℤ)) ^ 3 := by sorry

/-- The normalized cubic term, compared to a strict rational cutoff. -/
theorem leadingCoefficient :
    3820827868588028 * (34848147178744662 : ℤ) = 955206967147007 * 3 * 359506 ^ 3 ∧
    955206967147007 * (10000000000 : ℤ) < 274105525 * 34848147178744662 := by sorry

/-- For every sufficiently large order, there are two strictly sorted integer chains
with the same endpoint. The second chain is negated to close the polygon. One
integer shear separates all side lengths. The determinant sum is twice its area. -/
theorem allOrders (n : ℕ) (hn : 359509 ≤ n) :
    ∃ (u v : Chain) (m : ℤ),
      Ordered u ∧ Ordered v ∧ u.length + v.length = n ∧
      run u = run v ∧ rise u = rise v ∧
      (u ++ v).Pairwise (fun e f ↦ normSq m e ≠ normSq m f) ∧
      6 * 359506 ^ 3 * (wedges u + wedges v) ≤ 4 * 3820827868588028 * (n : ℤ)^3 +
        359506 * 1000000000000000000 * (n : ℤ)^2 := by sorry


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

/-- A strictly convex lattice n-gon with distinct Euclidean side lengths and
an explicit cubic bound for twelve times its area, at every n ≥ 359509. -/
theorem latticePolygons (n : ℕ) (hn : 359509 ≤ n) :
    ∃ p : Chain, p.length = n ∧ StrictBoundary p ∧
      p.Pairwise (fun e f ↦ e.1 ^ 2 + e.2 ^ 2 ≠ f.1 ^ 2 + f.2 ^ 2) ∧
      6 * 359506 ^ 3 * shoelace 0 0 p ≤
        4 * 3820827868588028 * (n : ℤ)^3 + 359506 * 1000000000000000000 * (n : ℤ)^2 := by sorry

/-- Upper limit certificate at accuracy 1/d, with an explicit threshold. The
inequality is cleared of denominators and the shoelace sum is twice the area. -/
theorem eventualUpper (d n : ℕ) (hd : 0 < d) (hn : 1000000 * d ≤ n) :
    ∃ p : Chain, p.length = n ∧ StrictBoundary p ∧
      p.Pairwise (fun e f ↦ e.1 ^ 2 + e.2 ^ 2 ≠ f.1 ^ 2 + f.2 ^ 2) ∧
      34848147178744662 * (d : ℤ) * shoelace 0 0 p <
        2 * (955206967147007 * (d : ℤ) + 34848147178744662) * (n : ℤ)^3 := by sorry
end SevenRows
