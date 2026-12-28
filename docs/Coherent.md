# Coherent EPPA for finite tournaments

**Theorem.** Every finite tournament admits a coherent finite extension for all its partial automorphisms.

For a finite tournament $A$ we construct an induced copy $j(A)$ in a finite tournament $C$ and choose automorphisms extending all partial automorphisms of $A$. For $p:D\to E$ and $q:E\to F$ we prove

$$
\Phi(p)j(x)=j(p(x))\quad(x\in D),\qquad
\Phi(q)\Phi(p)=\Phi(q\circ p)\quad\text{on }C.
$$

Products of maps act from right to left. The second identity uses the whole intermediate set $E$, as in [Siniora and Solecki, Definitions 1.2–1.3](https://e.math.cornell.edu/people/ssolecki/papers/SinioraSolecki.pdf#page=2).

The starting point is [ordinary EPPA for finite tournaments](Proof.md). Take a finite witness $B$ and identify $A$ with its induced copy in $B$. Arbitrary extensions in $B$ need not respect composition. We use them only to choose one change of coordinates for each subset. A group of translations will do the composing.

## 1. Coordinates for the partial maps

Choose a representative $S$ of each isomorphism type of induced subtournament of $A$, including the empty type. Write $\mathcal S$ for the representatives. For every subset $D$ of $A$ fix an isomorphism $u_D:D\to S$ onto its representative. Set

$$
H_S=\operatorname{Aut}(S),\qquad P=\prod_{S\in\mathcal S} H_S.
$$

For $p:D\to E$ the sets $D$ and $E$ have the same representative $S$. Define $a_p\in P$ by putting $u_E p u_D^{-1}$ in factor $S$ and the identity in the other factors. For composable maps the middle isomorphisms cancel, giving

$$
a_{q\circ p}=a_q a_p.
$$

## 2. A tournament on a power of the ordinary witness

Put $G=\operatorname{Aut}(B)$ and $X=B^P$. The group $G$ and each $H_S$ have odd order. Indeed, a nontrivial involution would interchange two vertices and reverse the arrow between them, and Cauchy's theorem excludes even order.

On $X$ use all coordinatewise automorphisms in $G^P$ and all shifts

$$
(R_h x)_i=x_{ih}\qquad (h,i\in P).
$$

Here $R_hR_k=R_{hk}$, since the coordinate selected at $i$ is $(ih)k$. Shifts permute the coordinate groups, so the generated group $W$ is an image of $G^P\rtimes P$ and has odd order.

Prescribe $x\to y$ whenever $x_i\to_B y_i$ in every coordinate. This rule is asymmetric and $W$-invariant. On each remaining orbit of unordered pairs, choose either orientation of one pair and transport it by $W$. Two choices of transporter cannot give opposite orientations, since an element interchanging the endpoints has even order. This gives a tournament $C$ on $X$ with $W\leq\operatorname{Aut}(C)$. The constant tuples $\Delta b$ induce a copy of $B$. Let $j$ be the restriction of $\Delta$ to $A$.

## 3. The choice of extensions

For each $D$ of type $S$ and each $i\in P$, let $i_S$ denote its $S$-coordinate. The map $i_Su_D:D\to S$ is a partial automorphism of $A$. By ordinary EPPA choose any extension $t_{D,i}\in G$ of this map. Put

$$
(T_Dx)_i=t_{D,i}(x_i),\qquad
\Phi(p)=T_E^{-1}R_{a_p}T_D\quad(p:D\to E).
$$

All three factors lie in $W$. For $x\in D$ the coordinate calculation is

$$
\begin{aligned}
(R_{a_p}T_Dj(x))_i
  &=(i a_p)_S u_D(x)\\
  &=i_S u_E(p(x))\\
  &=(T_Ej(p(x)))_i .
\end{aligned}
$$

Applying $T_E^{-1}$ proves extension. For $q:E\to F$ the same $T_E$ appears on both sides of the intermediate step. Thus, on every tuple,

$$
\begin{aligned}
\Phi(q)\Phi(p)
 &=T_F^{-1}R_{a_q}T_E T_E^{-1}R_{a_p}T_D\\
 &=T_F^{-1}R_{a_q a_p}T_D\\
 &=\Phi(q\circ p).
\end{aligned}
$$

Every partial identity, including the empty map, is sent to the identity of $C$. In particular, the construction also covers the empty input. It uses exactly $|B|^{|P|}$ vertices.

The use of one representative per type is related to [Brenner, Hubička and Konečný, Lemma 3.1](https://arxiv.org/html/2610.39760v1#S3). The power and its shifts supply the required homomorphic extensions and make the formula work with arbitrary choices of ordinary lifts.

## Guide to the formal proof

The [public theorem](../EPPATournaments.lean#L19) spells out the assignment and its laws. The auxiliary declarations below are in `TournamentEPPA.Coherence`.

| Step | Formal result |
| --- | --- |
| Compose maps through the representative | [`offset_mul`](../EPPATournaments/Coherent.lean#L97) |
| Relate a shifted row to the partial map | [`row_offset`](../EPPATournaments/Coherent.lean#L115) |
| Orient the power while retaining the diagonal | [`power_tournament`](../EPPATournaments/Coherent.lean#L156) |
| Choose the coordinate automorphisms | [`twists`](../EPPATournaments/Coherent.lean#L194) |
| Prove coherence and extension | [`lift_mul`](../EPPATournaments/Coherent.lean#L207) and [`lift_extends`](../EPPATournaments/Coherent.lean#L213) |
| Upgrade an arbitrary ordinary witness | [`upgrade`](../EPPATournaments/Coherent.lean#L234) |

[Back to the statements and verification instructions](../README.md)
