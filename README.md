# A seven-row construction of lattice polygons with distinct side lengths

## Formal claim

For every integer n at least 359509 there exists a closed chain of n integer edge vectors with strict clockwise support at all nonincident vertices, pairwise distinct squared lengths and area at most (955206967147007 / 34848147178744662) n³ + (10¹⁸ / (12 · 359506²)) n². There is also a bound with leading coefficient 955206967147007 / 34848147178744662 + 1/d for each positive integer d and all n at least 10⁶d.

Area is half the clockwise shoelace sum. The upper limit for the minimum follows by taking minima and then letting d grow. Existence and optimality of a limiting constant remain open here.

## Result

Let \(B(n)\) be the minimum area of a convex lattice polygon with \(n\) genuine vertices and pairwise distinct Euclidean side lengths, as in [MathOverflow 519868](https://mathoverflow.net/questions/519868). Put \(N=359506\) and \(a=3820827868588028\). For every integer \(n\ge N+3\) we construct such a polygon with

\[
 B(n)\le \frac{a}{3N^3}n^3+\frac{10^{18}}{12N^2}n^2.
\]

Consequently

\[
 \limsup_{n\to\infty}\frac{B(n)}{n^3}
 \le \frac{955206967147007}{34848147178744662}
 <0.0274105525.
\]

For every positive integer \(k\) the unpadded family has \(Nk\) edges and area
\[
 A_k=\frac{ak^3+50588081253k^2-2500220k}{3}.
\]
The construction gives a one-sided bound. Convergence, optimality and the exact relation to the unrestricted minimum remain open here.

## Edge chains and area

Represent an edge by a pair of integers \((x,y)\) with \(y>0\). Use two chains \(U,V\), each sorted by strictly increasing \(x/y\), with the same vector sum. In the polygon use the entries of \(U\) in order, then the **negatives** of the entries of \(V\) in order. This closes the walk. It is clockwise and strictly convex when there are at least three edges. Indeed, after any edge \(e\), the clockwise determinants \([e,f]=e_y f_x-e_x f_y\) of the subsequent edges in cyclic order start positive and end negative, with at most a single zero between the two blocks. The directions occur in clockwise cyclic order with no repeated ray. For each fixed edge \(e\), at most one other edge points in the direction opposite to \(e\). The determinants sum to zero by closure and they cannot all vanish. Hence every nonempty proper prefix of the ensuing edges has strictly positive determinant against \(e\). All other vertices lie strictly on the right of each directed side, proving the assertion.

If no vector belongs to both chains, the questioner's integer shear separates all lengths. Choose a nonnegative integer \(b\) such that \(|x|\le b\) for every entry of both chains. Set \(m=2b+1\) and apply \((x,y)\mapsto(x+my,y)\). The new horizontal coordinates are positive on the two positive-height chains. Increasing \(y\) strictly increases both the new horizontal coordinate and \(y\). For fixed \(y\) the new horizontal coordinate increases strictly with \(x\). Thus squared lengths are distinct, even after negating the second chain. The shear preserves the lattice, determinant and area. Our use of unequal multiples in opposite directions is motivated by [the discussion of the question](https://mathoverflow.net/questions/519868#comment1357489_519868).

For a chain \(L\), write \((X,Y)\) for its vector sum and set
\[
 W(L)=\sum_{i<j}[L_i,L_j].
\]
Twice the area of the polygon is \(W(U)+W(V)\) by the shoelace formula, since the cross term between the two halves vanishes. For a positive-slope chain \(u\), let \(D(u)\) consist of the reversed chain with \(x\) negated, followed by \(u\). It has displacement \((0,2Y)\) and \(W(D(u))=2(W(u)+XY)\).

## Exact construction

The seven rows are indexed by \(1\le j\le7\). Choose

\[
 R=(38588,19942,13237,9420,6579,3109,2028),\qquad
 Z=(17673,7594,2970,0,0,0,0),\qquad m_0=3275.
\]

For each row \(j\), take all integer pairs \((b,d)\) satisfying \(0\le b<kR_j\), \(1\le d\le j\), and \(\gcd(d,j)=1\). Set \(p=(bj+d,j)\). Use \(p\) in the positive-slope chain \(u\) if \(b\ge km_0\), and in \(v\) otherwise. When \(b<kZ_j\), replace that entry by \(2p\) and also include \(p\) in the other chain. In each chain sort by slope. Indeed the primitive slopes are distinct as \(0<d/j\le1\) is reduced. The two chains are disjoint. Both chains have entries of height at most seven. Reflection gives \(U=D(u),V=D(v)\).

For direct integer verification, summarize a chain by \((c,h,p,d)=(\#L,Y,2X,6W)\). Concatenation adds the first three coordinates. The final coordinate is \(d+d'+3(hp'-ph')\). A unit cell is the ordered list at \(b=0\) for its fixed pattern of occupied rows, signs and doublings. Translating this cell by consecutive integer shears \(b=s,\ldots,s+t-1\) and concatenating gives

\[
 (tc,th,tp+th(2s+t-1),td+(t^3-t)h^2).
\]

The formula follows by induction using concatenation. The row patterns change only at the following breakpoints multiplied by \(k\).

\[
 0,2028,2970,3109,3275,6579,7594,9420,13237,17673,19942,38588.
\]

The unit cells, in that order, have these summaries.

| Interval index | \(u\) | \(v\) |
|---|---|---|
| 1 | (4,9,10,54) | (18,100,102,8550) |
| 2 | (4,9,10,54) | (12,58,60,2892) |
| 3 | (2,3,4,6) | (12,52,54,2394) |
| 4 | (2,3,4,6) | (10,40,42,1266) |
| 5 | (10,40,42,1266) | (2,3,4,6) |
| 6 | (6,20,22,318) | (2,3,4,6) |
| 7 | (6,18,20,270) | (1,1,2,0) |
| 8 | (4,10,12,78) | (1,1,2,0) |
| 9 | (2,4,6,12) | (1,1,2,0) |
| 10 | (2,3,4,6) | (0,0,0,0) |
| 11 | (1,1,2,0) | (0,0,0,0) |

The final counts are \(109900k,69853k\), so the reflected order is \(Nk\). The heights are both \(H=294340k\). Summing across the two quarters gives

\[
 p_u+p_v=6161189008k^2+73934k,\qquad
 d_u+d_v=2201202619331896k^3+35890961826k^2-5000440k.
\]

Hence \(6A_k=d_u+d_v+3H(p_u+p_v)\), giving the exact formula in the result.

## Filling every remaining order

Take \(k=\lfloor(n-3)/N\rfloor\) and \(r=n-Nk-1\), so \(k\ge1\) and \(2\le r\le359507\). Put \(L=38588k\). Append the vectors \((L+i,1)\), \(1\le i\le r\), to \(U\) and their sum \((r(2L+r+1)/2,r)\) to \(V\). All new slopes exceed the old upper bound \(L\). The sum cannot be an individual appended entry since \(r\ge2\). Thus both chains stay ordered, disjoint and matched in displacement. They have exactly \(n\) entries in total. The shear construction applies.

For the padded area \(A\), concatenation gives
\[
 12 A=12 A_k+12 H r(2L+r+1)+r^3-r.
\]
The right side is at most \(4ak^3+10^{18}k^2\). Indeed, after subtracting \(4ak^3\) and dividing by \(k^2\), an upper bound is
\[
 4\cdot50588081253+12\cdot294340\cdot359507(77176+359507+1)+359507^3
 <10^{18}.
\]
Using \(k\le n/N\) proves the claimed inequality.

## Formal scope

The first and third Lean statements concern positive-height edge chains. The second is a purely numerical identity and inequality. The theorem `SevenRows.sevenRowFamily` gives the finite quarter chains for all positive scales and verifies the exact area expression. The theorem `SevenRows.leadingCoefficient` verifies the rational comparison by cross multiplication. The theorem `SevenRows.allOrders` constructs the ordered chains with matching displacement, distinct squared lengths after integer shear and the stated determinant-sum bound at every order \(n\ge359509\). The construction of the actual boundary appears in the last two theorems.

The two further statements use the full boundary. The predicate `StrictBoundary` requires at least three edges, zero displacement in each coordinate and strict clockwise support at every nonincident vertex. In terms of cyclic edge order, after an edge e, every nonempty proper prefix of the remaining edges must have a sum strictly to the right of e. The proof combines this condition with distinct squared lengths to obtain the polygon in `SevenRows.latticePolygons`. Its area is evaluated by the clockwise shoelace recursion on the actual sheared edges, starting at the origin. The theorem `SevenRows.eventualUpper` gives the quantitative upper-limit certificate
\[
 \forall d\in\mathbb N_{>0},\quad n\ge10^6d
 \quad\Longrightarrow\quad
 \frac{B(n)}{n^3}<\frac{955206967147007}{34848147178744662}+\frac1d.
\]
For each such pair of positive integers \(d,n\), the statement supplies a strictly supported integer boundary with distinct squared edge lengths and proves the displayed inequality in cleared integer form for the area of that polygon. The passage to the minimum and the real upper limit uses the elementary order properties of the minimum and the fact that \(1/d\) tends to zero.

## Attribution

The question by wonju8888, [Smallest convex lattice n-gon with all side lengths different?](https://mathoverflow.net/questions/519868), explains the reduction by integer shear. [Fedor Petrov's comment](https://mathoverflow.net/questions/519868#comment1357489_519868) suggests using unequal multiples in opposite directions. We use both ideas. The new numerical bound and exact finite constructions build on earlier private calculations with seven rows. No historical priority is asserted.


## Motivation and related formal work

[Smallest convex lattice n-gon with all side lengths different?](https://mathoverflow.net/questions/519868) by wonju8888. The comparison is limited to identified sources and does not establish priority.

## Verified declarations

The list follows the Comparator configuration. See [the signatures](Challenge.lean) and [their proofs](Solution.lean). Each target was replayed locally with Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron.

- `SevenRows.sevenRowFamily`
- `SevenRows.leadingCoefficient`
- `SevenRows.allOrders`
- `SevenRows.latticePolygons`
- `SevenRows.eventualUpper`

The determinant sum of an ordered positive-height chain is nonnegative and is strictly positive for a chain of at least two edges. The area interpretation for quarter chains requires the matching rises and the nondegenerate reflected boundary used here.

## Authorship and scope of review

Prepared with OpenAI Codex. AI assistance covered the mathematics, Lean code, tests and exposition. The human role is direction and the publication decision. See [formalization metadata](formalization.yaml) for model and review details. No independent human peer review is claimed.
