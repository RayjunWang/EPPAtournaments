Let $(A,r)$ be a finite tournament. Write $\mathcal P(A)$ for its partial automorphisms. We prove
$$
\begin{gathered}
\exists\ \text{a finite tournament }(B,s)
\ \text{and an induced embedding }e:A\hookrightarrow B\\
\forall p\in\mathcal P(A)\ \exists g\in\operatorname{Aut}(B,s)\
\forall x\in\operatorname{dom}p,\qquad g(e(x))=e(p(x)).
\end{gathered}
$$

The key is to realize the partial maps on distinct points of a single finite **odd-order group action**. An odd-order group cannot interchange two points. Thus it admits an invariant orientation of all pairs, and the requests between two-element subtournaments let us prescribe the orientation on the copy of $A$.

We construct the points as words obtained from a coloring of a compact graph. The critical estimate is a uniform bound on the number of colors after deleting edges. It lets us choose a finite sequence of group elements *before* choosing the deletion that the sequence will repair.

## 1. A graph on which increments have potentials

Use a finite index set $I$ of requests $p_i$. One may represent a request by a permutation of $A$ and a domain on which it is an isomorphism. A bijection between the complements completes any given partial map to such a permutation.

Take a product $P$ with a coordinate for every finite odd-order group equipped with an $I$-tuple of elements, using finite standard sets for the carriers. Write $s_i$ for the point whose value in each coordinate is entry $i$ of that tuple. The base graph $T$ has edges
$$
(x,i)\colon x\longrightarrow xs_i.
$$
Finite factors are discrete. The product is compact Hausdorff with a clopen base. Each locally constant map on it factors through a finite subproduct by compactness.

For every finite group $H$ of odd order and every locally constant edge assignment $a$ into $H$, there is a locally constant $b$ with
$$
b(xs_i)=a(x,i)b(x).
$$
Indeed, factor $a(x,i)=\bar a(\pi(x),i)$ through a finite projection $\pi:P\to Q$ and put $q_i=\pi(s_i)$. Consider the permutations of $Q\times H$ of the form
$$
(u,h)\longmapsto (uq,d(u)h),\qquad q\in Q,\quad d:Q\to H.
$$
Their group has odd order $|Q||H|^{|Q|}$. Use right actions and take the tuple $t_i$ given by $q_i$ and $d(u)=\bar a(u,i)$. A coordinate of $P$ gives a homomorphism $\eta$ sending $s_i$ to $t_i$. Choose the unique $u$ for which
$$
(u,1)\cdot\eta(x)=(\pi(x),b(x)).
$$
The first-coordinate permutation ensures uniqueness, and the second coordinate defines $b(x)$. The same $u$ works for $xs_i$, giving the identity. This is `EPPA.Product.base_potential`.

The property passes to closed subgraphs. One can extend a finite-valued continuous function from a closed subset by separating its fibers with clopen sets. We also use the following selection argument. If a finite choice needs to work on every lift of an edge, and the violating lifts for each fixed choice form a compact set, their image is closed. The open sets of admissible choices have a finite disjoint clopen refinement whenever they cover.

## 2. Lifts and separation

For $k$-element subsets of $A$ form a graph $L_k$ over $T$ with edges
$$
(x,S)\longrightarrow(xs_i,p_i S)
\qquad(S\subseteq\operatorname{dom}p_i,\ |S|=k).
$$
We seek a locally constant finite coloring which is **flat**, meaning equal at the ends of every edge, and **separating**, meaning injective on the lifts of each base vertex.

Here is the general lifting assertion proved in `EPPA.Graph.Part.lifting`. Let $L$ be a graph over $T$ with compact zero-dimensional Hausdorff vertex and edge spaces and continuous structure maps. Give it locally constant finite labels distinguishing vertices and edges within their respective fibers. Assume each endpoint map is injective on each edge fiber. Form the pair graph of ordered pairs of distinct lifts over the same vertex or edge, with coordinatewise incidence. **If every connected component of the pair graph projects injectively on vertices, then $L$ has a separating flat coloring.**

In this argument, vertices are in the same component if every locally constant finite flat coloring agrees on them. A graph is called connected if it is nonempty and all such colorings are constant. Component names can be taken to be the tuple of all flat tests. Each component is connected. Indeed, extend a flat test on one component to all vertices. The compact set of violating edges has names away from that component, so on a clopen neighborhood of its name the extension is flat. Set it constant elsewhere. Also, a descending chain of nonempty closed connected subgraphs has connected intersection, since an extended test flat on the intersection is flat on some member by compactness.

If the conclusion fails, some distinct vertices over one point lie in the same component. Otherwise finitely many tests separate all required pairs by compactness of the pair space, and their product works. Choose a minimal closed connected subgraph $D$ containing such a collision. The chain argument applies because distinct same-fiber pairs form a compact set, as detected by the labels. Every proper closed connected part of $D$ now projects injectively. Deleting any nonempty relatively open set of edges, keeping all vertices, therefore permits a separating flat coloring.

## 3. A bound independent of the deletion

Suppose a graph of the above kind has vertex fibers of size at most $m$ and already has a separating flat coloring. Define
$$
b_0=0,\qquad b_m=m(b_{m-1}+1).
$$
We show that $3^{b_m}$ colors suffice. Fibers of size at most one allow a constant coloring. For $m\ge 2$ take the least $k$ such that $3^k$ colors suffice, and suppose
$$
k>mt,\qquad t=b_{m-1}+1.
$$
Regard the colors $c(x)$ as elements of $K=\mathbb F_{3^k}$ and fix a $t$-dimensional $\mathbb F_3$-subspace $U$ of $K$. For each $m$-element color set $S$, let $W_S$ consist of the evaluations on $S$ of polynomials of degree at most $m-2$. We may choose
$$
g_S\in K^S\setminus(W_S+U^S),
\qquad
\dim_{\mathbb F_3}(W_S+U^S)\le k(m-1)+tm<km.
$$
Prescribe $g(x)=g_S(c(x))$ on every full fiber with color set $S$. The base vertices where all colors of $S$ occur form a closed set by compact projection. These sets are disjoint for distinct $S$, so the prescription extends continuously.

For each base edge $e$ interpolate a polynomial $P_e$ of degree at most $m-2$ with
$$
P_e(c(x))=g(y)-g(x)
$$
for all lifts $x\to y$ of $e$. Up to $m-1$ lifts this is interpolation at distinct points. With $m$ lifts both endpoint fibers are full with identical colors, so the prescribed differences vanish. Choose the polynomials locally constantly by the selection argument in Section 1.

The additive group of the polynomial space has odd order. A potential gives polynomials $H_v$ with increments $P_e$. Writing $\rho$ for projection to the base, we obtain a flat function
$$
f(x)=g(x)-H_{\rho(x)}(c(x)).
$$
On a full fiber its values cannot all lie in one coset of $U$, since $W_S$ contains constants and this would put $g_S$ in $W_S+U^S$. Each coset class therefore has fiber bound $m-1$ and inherits the original separating coloring. Applying induction within each class gives at most
$$
3^{k-t}\,3^{b_{m-1}}=3^{k-1}
$$
colors in total, a contradiction. The formal steps are `escape`, `interp_lc`, `reduce` and `recolor`.

## 4. The geometry of a minimal collision

Every base edge in the image of $D$ has at least two lifts. Otherwise there is a nonempty clopen region of the edge image with unique lifts, by the finite labels. Delete those lifts and use a flat $\mathbb F_3$-valued test separating the colliding vertices. Its increments descend through the unique lifts and are zero elsewhere. Subtract a base potential. The result is flat on all of $D$ and still separates that pair, contradicting connectedness.

Consequently two proper closed connected subgraphs cannot cover $D$. Each would have to supply exactly one lift per edge, with distinct endpoints over each incident vertex. Every vertex is incident to an edge, since a clopen neighborhood disjoint from the compact set of all endpoints would give a nonconstant flat test. Thus the two pieces would disconnect $D$.

No proper closed connected piece can contain a nonempty open set of edges either. Delete a nonempty clopen part of that set. Each remaining component meets the piece, since otherwise a clopen set of component names missing the piece would still give a separation after restoring the edges. If only one component extends outside the piece we get the forbidden two-piece cover. If several do, split their names into two clopen parts with one such component on either side and adjoin the original piece to each side. This again gives a cover by two proper connected pieces.

Every component of the pair graph projects in its first coordinate to a proper connected piece of $D$, by the injectivity hypothesis. Over any base edge there are only finitely many ordered pairs of lifts. We can therefore choose three base edges whose sets of pair-component names are pairwise disjoint. To avoid a previously used component, avoid the image of its first projection. That image is closed with empty interior in the base edge image, as one sees by restricting to a region of constant lift labels and following each of its finitely many continuous sections.

Separating these finite sets of names gives a flat test $\theta$ on ordered pairs with values in $\mathbb F_3$. Around the three edges select open sets $J_0,J_1,J_2$ of distinguished lifts, with at most one chosen lift per edge in each set. For each base edge represented in $J_i$, every ordered pair of distinct lifts has tag $i$ at both ends. This is `Case.zones`.

Two additional consequences are needed.

**Colors record the tag.** After deleting any nonempty open part of $J_0$, apply Section 3. For each ordered pair of distinct primary colors $a,b$, prescribe a supplementary function on vertices of those colors whose difference on a same-fiber pair is $\theta$. This is possible by separation and compactness. On retained lifts of these colors the increments agree over each base edge by flatness of $\theta$. Subtract a potential for the descended increments. This makes the function flat on the two colors and preserves the same-fiber differences. Recording the relevant coordinates at both colors gives a fixed finite palette of size $N$, independent of the deletion, such that the two refined colors determine $\theta$ (`Zones.uniform`).

**Levels can be prescribed before the cut.** Given any word $t_1,\ldots,t_s$ in $\{1,2\}$, there is a locally constant level function with values $0,\ldots,s$ and a nonempty open cut inside $J_0$. The cut lifts have both ends at level zero and all their companions have both ends at level $s$. A change across threshold $j$ is a unit step on a lift in $J_{t_j}$. Every other lift of the same edge then has both ends at zero.

To see the level construction, fix a distinguished lift over the first region. Start with the sources of its companions. Work backwards through the prescribed word. At step $j$, adjoin all neighbors, then saturate by the components obtained on deleting $J_{t_j}$. These operations preserve compactness. Each point reached from one source lies with that source in some proper connected piece, since intersecting proper connected pieces have proper connected union. Thus the distinguished source is never reached.

Moreover, any two distinct same-fiber vertices reached this way have tag zero. The proper pieces joining them to their respective starting points are disjoint, since otherwise their union would contain a collision. They are sections over their images. The intersection of these two images is connected. Indeed, extend a flat $\mathbb F_3$-test of the intersection to the first image. Its increments there and zero increments on the second image agree on the intersection. A potential on the union differs from the extension by a constant on the first image and is constant on the second. This forces the test to be constant. Pairing the two sections on that intersection therefore transports the tag of the two starting points, which is zero.

Enlarge the compact sets in forward order to nested clopen sets $M_1\supseteq\cdots\supseteq M_s$. Keep $M_j$ saturated for its deletion and ensure all neighbors of $M_{j+1}$ lie in $M_j$. This is possible by taking clopen neighborhoods in the component spaces. The first neighborhood can exclude the distinguished source and preserve the zero-tag condition by compactness of the forbidden pairs. Count how many $M_j$ contain each vertex. The neighbor condition bounds changes by one, and saturation restricts the threshold crossings. A companion of a crossing lift must stay at zero by the tag condition and uniqueness of the selected lift. Shrinking around the distinguished lift gives the required cut by continuity and compactness (`Zones.prepare`).

## 5. Restoring the deleted edges

For the fixed palette of size $N$ put
$$
Y=\mathbb F_3^N,\qquad Z=\mathbb F_7^Y,\qquad
z_i(y)=\begin{cases}1&y_i=0,\\2&y_i\ne 0.\end{cases}
$$
Use translations of the indices $Y$ and independent affine permutations at each index with multiplier in $\{1,2,4\}$. This wreath product has odd order $3^N\cdot 21^{|Y|}$. Coordinatewise multiplication by $z_j/z_i$ sends $z_i$ to $z_j$ and fixes the zero word.

Each $z_i$ can also be moved to zero by a sequence of steps each fixing all but at most one of the marks. Indeed, single-axis index translations are such steps. Acting only at the zero index by $u\mapsto 2u-1$ fixes all marks, as does acting only at the all-ones index by $u\mapsto 2u-2$. Conjugating by index translations gives both maps at any index. Composing the first with the inverse of the second gives translation by one there. Thus the allowed steps generate all word translations. Fix a common length bound $b$ for the finitely many paths.

Apply the levels construction to $(1,2)^b$, **then** take the refined coloring $c$ for the resulting cut. For each color $i$, let $S_{it}$ be the set of colors $h$ that occur together with $i$ in an ordered same-fiber pair of tag $t$. Since the two colors determine the tag,
$$
S_{i1}\cap S_{i2}=\varnothing.
$$
In every successive pair of slots, place the next step of the path from $z_i$ in a slot $t$ for which it fixes all $z_h$ with $h\in S_{it}$. This is possible because at most one mark moves. Use the identity in the other slot and pad shorter paths. Write $v(i,j)$ for the value after $j$ slots.

Assign to each vertex $x$ the word
$$
w(x)=v(c(x),\lambda(x)),
$$
where $\lambda$ denotes the level function. Over each base edge a single group element carries the source values of all its lifts to their target values.

- At a cut lift, send the source mark to the target mark while fixing zero. Every companion has value zero at both ends.
- At a threshold crossing, use the scheduled step or its inverse. All companions are at level zero and their marks are fixed by the choice of slot.
- In every other case the identity works.

Select the transporting elements locally constantly and take a potential $b_0$. The coloring
$$
x\longmapsto b_0(\rho(x))^{-1}\cdot w(x)
$$
is flat on all of $D$. It separates the source of a cut lift from the source of a companion, since their original words were a nonzero mark and zero and the correcting permutation is the same. This contradicts connectedness and proves the lifting assertion (`Zones.contradiction`).

## 6. Descending through the subset sizes

For distinct $k$-sets $S_1,S_2$ the union has size $\ell>k$. Its size is constant on each connected component of the pair graph of $L_k$. Assume the larger layers have separating flat colorings. Taking unions maps the component into $L_\ell$, so the union is uniquely determined over each base point of its image. The top layer has at most one lift per vertex, which starts the induction.

The induced tournaments on these unions all have the same isomorphism type, since that type is a finite flat test. Choose identifications $h_x$ with one representative $F$ by the union label. Each base edge in the image now has an increment
$$
h_{xs_i}\,p_i|_{S_1\cup S_2}\,h_x^{-1}\in\operatorname{Aut}(F).
$$
This group has odd order. An involution would interchange two vertices and reverse their edge, so Cauchy's theorem rules out even order. Taking a potential and composing each $h_x$ on the left with its inverse potential makes the two transported subsets constant along edges. The ordered pair is consequently determined by the base point on the whole component. The lifting assertion applies, completing the induction (`Tournament.all_layers`).

## 7. One finite witness

Factor the tuple of singleton colors through a finite subproduct $\pi:P\to Q$ with palette $J$. This gives distinct words $w_a\in J^Q$, distinguished already at the identity. With $q_i=\pi(s_i)$, flatness gives
$$
w_a(u)=w_{p_i(a)}(u q_i)
\qquad(u\in Q,\ a\in\operatorname{dom}p_i).
$$
Under the action $(q\cdot w)(u)=w(uq)$, the element $q_i^{-1}$ therefore sends each required $w_a$ to $w_{p_i(a)}$ (`Tournament.table`).

Orient $J^Q$ by choosing one orbit from each pair of opposite orbits of ordered pairs of distinct words. Opposite orbits are disjoint since $Q$ has odd order. All directed edges of $A$ on the marked words belong to one orbit if any exist, since every map between two directed edges is among the requests. Choose that orbit forward. This gives the required induced copy and makes the entire action preserve the tournament.

Finally, an injection from a subset is a bijection onto its image. Applying the construction to that bijection proves `solution` with the same finite witness and embedding for every domain and every partial automorphism.
