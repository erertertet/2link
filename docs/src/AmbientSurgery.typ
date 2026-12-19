// Standalone companion note. Build with build_ambient.py.
// Lines starting with //@ set the page footer and the PDF bookmark.
#set document(title: "Ambient surgery and sliceness of sphere links", date: none)
#set page(paper: "a4", margin: (x: 26mm, top: 24mm, bottom: 24mm))
#let ink = rgb("#192c3b")
#let teal = rgb("#00665e")
#let slate = rgb("#405669")
#let sans = ("Source Sans 3", "Segoe UI", "Arial")
#set text(font: "Libertinus Serif", size: 12.5pt, fill: ink, lang: "en")
#set par(justify: true, leading: .66em, spacing: 1.13em)
#show math.equation.where(block: true): set block(above: .6em, below: .6em)
#show link: set text(fill: teal)
#let title(s) = block(above: 0pt, below: 12pt, sticky: true)[
  #text(font: sans, size: 21pt, weight: "semibold", tracking: -.28pt)[#s]]
#let sub(s) = block(above: 12pt, below: 5pt, sticky: true)[
  #text(font: sans, size: 14pt, weight: "semibold", fill: teal)[#s]]
#let tag(t) = text(weight: "bold", fill: teal)[#t]
#let call(t) = block(above: 10pt, below: 10pt, width: 100%, stroke: (left: 1.65pt + teal), inset: (left: 11pt, y: 1pt))[
  #set par(justify: false, leading: .60em)
  #t]
#let small(t) = block(above: 9pt, below: 6pt)[
  #set text(size: 11.25pt, fill: slate)
  #set par(leading: .58em, justify: false)
  #t]
#let qed = box[$square.filled$]
#let iso = $≅$
#let ab = math.upright("ab")
#let Spin = math.op("Spin")
#let SO = math.op("SO")
#let Frac = math.op("Frac")
#let tr = math.op("tr")
#let setN = math.cal("N")
#let Fp = $bb(F)_p$
#let Ftwo = $bb(F)_2$
#let su = "https://arxiv.org/pdf/1305.6542"
#let co = "https://scispace.com/pdf/slice-links-in-3b2dbvcz4s.pdf"
#let ms = "https://arxiv.org/pdf/2610.38979"
#let st = "https://doi.org/10.1016/0021-8693(65)90017-7"
#let kr = "https://msp.org/gt/2001/5-1/gt-v5-n1-p01-p.pdf"
#let ka = "https://doi.org/10.2307/1998268"
#let mag = "https://webhomes.maths.ed.ac.uk/~v1ranick/papers/fox4.pdf"
#let ti = "https://arxiv.org/pdf/2612.22867v1"
#let fs = "https://arxiv.org/pdf/2603.16763v1"
#let os = "https://arxiv.org/pdf/2403.16102v3"
#let sm = "https://arxiv.org/pdf/0912.2877"
//@Results and dependencies | Results and dependencies
#title[Ambient surgery and sliceness of sphere links]
Let $X$ be a closed, oriented, simply connected smooth 4-manifold. Let $L$ be an ordered union of $m >= 1$ disjoint oriented smoothly embedded 2-spheres in $X$, with $[L_i]=0$ in $H_2(X;ZZ)$ unless otherwise stated. Here _slice_ means bounding disjoint smooth 3-balls in $X times I$ at the bottom end. Equivalently, $L$ is smoothly concordant to a local unlink. All concordances are proper, with no requirement on their height function.

#sub[1   How far does ambient surgery go?]
#call[
  *Theorem A.* Place a Seifert 3-manifold for each component at its own constant depth and attach vertical collars. Some such choice can be changed to balls by component-preserving ambient 1- and 2-surgeries if and only if $L$ is a boundary link.
]
Theorem B gives an exact test for the specified surgeries on arbitrary initial fillings. Proposition 3.1 lets height vary across one sheet and applies to explicit nonboundary examples. These results use no parafree theorem.

#sub[2   What can replace the ambient 4-sphere?]
Put $G=pi_1(X without L)$, $F=F_m$, and $gamma_(q+1) G=[G,gamma_q G]$, starting with $gamma_1 G=G$. The map $j:F->G$ sends the free generators to based positive meridians.
#call[
  *Theorem C.* The link is slice if and only if for every $q>=2$,
  $ j_q:F slash gamma_q F -> G slash gamma_q G quad "is an isomorphism." $
  *Theorem D.* If the intersection form of $X$ is definite, this condition holds for every such link. If $X$ contains a smooth sphere of square zero representing a nonzero class, it admits infinitely many pairwise nonconcordant two-component examples.
]
The positive direction of C uses a group theorem. The geometric implication from a suitable target group is proved in §§4-6. The curvature lemma in §7 and the examples in §8 use no parafree input.

#call[
  *Theorem E (§9).* For two links whose corresponding spheres are homologous, a direct geometric induction works if $m-1$ common classes form a basis of a direct summand of $H_2(X)$. This case allows essential spheres.
]

#sub[How to read the proofs]
The short group argument uses #link(ti)[Tursunbaev and Ignatev, Theorem 1.1] and #link(fs+"#page=24")[Fisher and Sánchez-Peralta, Corollary 4.9]. Appendix A derives the needed group statement following Tursunbaev and Ignatev, with an ordered series argument adapted from #link(os)[Okun and Schreve]. It retains substantial group theory. The geometric results here are research arguments offered for checking. No general direct geometric slicing proof is claimed.

#pagebreak()
//@Exteriors and concordance | 1. Exteriors and concordance
#title[1   What the exterior remembers]
Write $E_L=X without "int"(nu L)$ and $M=X times I$. All unmarked homology groups have integral coefficients. A filling $Y$ in $M$ is a disjoint union of connected, oriented, proper smooth 3-manifolds $Y_i$ with $partial Y_i=L_i times {0}$ and with no other boundary. Its exterior is $E_Y$. The orientation conventions fix the signs of the meridians.

#sub[The first two homology groups]
The Thom sequence for $(X,E_L)$ contains
$ 0 -> H_2(E_L) -> H_2(X) -> ZZ^m -> H_1(E_L) -> 0. $
The first zero uses $H_1(L)=0$. The middle map pairs with the classes of the components, so is zero. Thus $H_1(E_L)=ZZ^m$ on meridians. Van Kampen shows they normally generate $G$. For any filling the top copy of $X$ lies in $E_Y$, so the maps $H_(r)(E_Y)->H_(r)(M)$ split onto for all $r$. Thom isomorphism now gives
$ H_1(E_Y)=ZZ^m, quad 0 -> H_1(Y) -> H_2(E_Y) -> H_2(X) -> 0. $
The first arrow in the short exact sequence takes a loop to the torus of its normal circles. The meridians normally generate $pi_1 E_Y$ by general position applied to null disks in $M$.

#sub[Necessity in Theorem C]
If $Y$ consists of balls, then $H_2(E_Y)$ comes from the simply connected top copy of $X$. For $Q=pi_1 E_Y$, the Hopf sequence $pi_2 E_Y -> H_2(E_Y) -> H_2(Q) -> 0$ gives $H_2(Q)=0$. The composite $F -> G -> Q$ is an isomorphism on $H_1$. By #link(st)[Stallings' integral theorem] it induces isomorphisms on all lower central quotients.

For any group, elements generating its abelianization generate each nilpotent quotient. Indeed the successive factors are generated by iterated commutators in those elements. Thus $j_q$ is onto, and the composite just considered proves it is injective. This also explains why the choice of paths to meridians does not affect the test.

#sub[Balls and cylinders]
Cap a local unlink above a concordance to obtain balls. Conversely, remove a small round 3-ball from the interior of each bounding ball and extend the exposed sphere to the top along a thin tube. Choose disjoint arcs from interior centers to distinct prescribed top points, initially normal to the fillings and otherwise missing them, using $1+3<5$. In each arc's normal 4-disk transport a small round 2-sphere in a 3-plane. Round the junction and use product collars. This gives the required cylinders. Oriented sphere parametrizations can be matched by collar isotopies by #link(sm)[Smale's theorem in the smooth form of Li and Watts].

#pagebreak()
//@The direct construction | 2. Exactly when separate Seifert levels work
#title[2   Separate Seifert levels]
A _boundary link_ bounds pairwise disjoint connected oriented Seifert 3-manifolds in $X$. Every link under consideration has individual Seifert manifolds $V_i$ avoiding all other components. Indeed the cohomology class dual to the #box[$i$th] meridian gives a map $E_L -> S^1$ angular on the #box[$i$th] boundary tube and constant on the others. This boundary prescription follows from $H^1(S^2 times S^1)=ZZ$. Take a regular fiber, complete it radially and discard closed components.

Choose distinct $0<h_i<1$. Form $Y_i$ from $V_i times {h_i}$ and $L_i times [0,h_i]$ by rounding corners. These fillings are disjoint even if the $V_i$ intersect in $X$.

#sub[One generator per level]
Read the exterior from the top down. Before meeting a sheet the only material in the next slab consists of collars of previously encountered components. At the new sheet cut the exterior along the wall traced by the interior of $V_i$ from its level down to the bottom of this slab. The complement with this wall removed retracts upward to the old exterior by vertical motion. A vertical segment from below that could hit the new sheet has already been removed. The wall misses the old collars. Its two sides are connected because $V_i$ is connected and two-sided.

Restoring the wall adds at most one generator. In van Kampen's theorem a product neighborhood of the open wall meets the cut complement on two sides, either of which carries its entire fundamental group. The one joining path can be closed by going just over the sheet and is a meridian. This argument may be made in the open complement before rounding. Induction gives a generating set of $pi_1 E_Y$ consisting of one based meridian per component.

#sub[Proof of Theorem A]
By #link(su+"#page=9")[Sunukjian, §4], an ambient 1-surgery adds a relation to the exterior group and an ambient 2-surgery preserves that group. With components kept separate, the meridians persist. If these operations give balls, their exterior group $Q$ is therefore a quotient of $F$ on these meridians. By §1 the quotient map is an isomorphism on every nilpotent quotient. Residual nilpotence of $F$ makes it an isomorphism.

Each based generator is conjugate to the corresponding boundary meridian transported along the connected filling. Consequently $G -> Q iso F$ sends each meridian to a conjugate of its own free generator. Realize this map on $E_L$ with target a bouquet of circles. On each boundary tube it is freely homotopic to the corresponding angular map since the bouquet is aspherical. Prescribe those maps on the tubes. Regular fibers of one interior point per circle give disjoint Seifert manifolds after radial completion.

Conversely, for disjoint $V_i$ a push into a common level followed by a small separation leaves inward push-offs of all loops null in the empty top region. The surgery argument in §3 gives balls. #h(1fr)#qed

#pagebreak()
//@Peripheral loops | 3. A criterion for arbitrary initial fillings
#title[3   A criterion for a given filling]
Set $Pi=pi_1 E_Y$. Write $mu_i$ for a based meridian. On the normal circle bundle of $Y_i$ the #box[$i$th] meridian coordinate in $H^1(E_Y)$ has degree one on each fiber. The Gysin sequence forces the Euler class to vanish. Choose the normal framing so that the first vector gives a section on which this coordinate vanishes. One obtains it from any section by subtracting its coordinate in $H^1(Y_i)$. Denote the corresponding push-off homomorphism by $lambda_i:pi_1 Y_i -> Pi$. It is defined up to the basing choices. Each image commutes with $mu_i$.

#call[
  *Theorem B.* Component-preserving ambient 1- and 2-surgeries take $Y$ to balls exactly when there is a finitely normally generated normal subgroup $K$ of $Pi$ with
  $ K=[Pi,K], quad lambda_(i)(pi_1 Y_i) subset.eq K quad (1<=i<=m). $
  The operations are interior, preserve orientations and keep the given boundary. No additional components may be born.
]

#sub[Why killing the push-offs suffices]
Suppose every $lambda_i$ is trivial. For a link of attaching circles in the $Y_i$, each preferred push-off bounds a disk in the exterior. By general position the disks are smoothly embedded and disjoint, since $2+2<5$. Join their boundaries back to the circles by radial collars in the first normal direction.

If $X$ is spin, the chosen normal framing induces a spin structure on each $Y_i$. A spin-compatible integral surgery along an attaching circle can be performed over its disk. Indeed the two surgery framing vectors and the second normal vector give a 3-frame of the disk normal bundle on the boundary. Its extension obstruction in $pi_1 SO(3)=ZZ slash 2$ is exactly the spin extension obstruction for the attaching 2-handle, by splitting off the radial line and the second normal line. Thickening the disk in the first two framing directions realizes the surgery.

If $X$ is nonspin, an odd sphere in the top region changes this parity. Hurewicz and the nonzero $w_2(X)$ give a spherical class pairing to one. Represent it by an embedded sphere in a top collar and tube the disk to it if necessary. Use general position again for all spheres and tubes.

Finally every compact oriented spin 3-manifold with one sphere boundary can be changed to a ball by spin surgeries in its interior. Cap it, use the dual of #link(ka)[Kaplan's even surgery presentation] for the specified spin structure and move the attaching link off the cap. The cap's complement in the resulting $S^3$ is a ball. This proves the assertion for trivial push-offs.

#pagebreak()
//@The ambient moves | 3 continued. Realizing the kernel
#title[Realizing the kernel by tubes]
#sub[What the two moves do]
Consider an ambient 1-surgery on $Y_i$ along an arc with both ends in a small patch of $Y_i$. Close the arc using a short path in the patch, pushed to the normal boundary, to obtain a based exterior element $g$. Any $g$ can be used, and finitely many such arcs can be chosen disjoint. The exterior relation is
$ mu_i = g mu_i g^(-1). $
Indeed the dual 2-handle identifies the two normal circles along the arc. Viewed from the new end the dual exterior handle has index four. The new tube adds a loop to $Y_i$ whose push-off follows the arc and the short return, hence represents $g$ up to powers of $mu_i$. Normalizing the meridian coordinate removes this ambiguity. For arbitrary endpoints one closes the arc along the old component and obtains the same description after basing.

Ambient 2-surgery gives exterior trace handles of index three in both directions. In either move old loops can be moved off the attaching region, since they can avoid the points or the core circle in the 3-manifold. Their preferred push-offs therefore pass to the new group. The normalization is preserved since these moves preserve the meridian basis of first homology.

#sub[Proof of the criterion]
If surgery succeeds, let $K$ be the kernel of the resulting map to the ball exterior group. It is normally generated by finitely many lifted 1-surgery relations. The old push-offs die because the final components are simply connected. By §1 the target has zero second group homology, and first homology is unchanged. The five-term exact sequence for the quotient gives $K slash [Pi,K]=0$.

Conversely, assume the condition of Theorem B. Since meridians normally generate $Pi$, the commutators $[mu_i,k]$ for $k in K$ normally generate $[Pi,K]$. Indeed in the quotient every conjugate of each meridian centralizes the image of $K$. A finite subcollection suffices since $K$ is finitely normally generated. Realize precisely these relations by the tubes above. In $Pi slash K$ all old push-offs vanish, and each new loop also has trivial preferred push-off because its arc represents an element of $K subset.eq [Pi,Pi]$. Apply the disk construction on the preceding page. #h(1fr)#qed

#small[
  Two consequences illustrate the scope. Disjoint integral homology 3-ball fillings suffice, since their fundamental groups are perfect and the normal closure of the push-offs is perfect. By #link(co+"#page=6")[Cochran's Examples 4.1 and 4.3] there are slice nonboundary links. Theorem A rules out all choices of separate Seifert levels for them.
]
#call[Why making the group abelian fails. For $m>=2$ any final ball group must retain the nonzero commutator of two distinct meridians modulo $gamma_3$, by §1. Once those meridians commute, no sequence of the indicated moves can restore that commutator.]

#pagebreak()
//@Varying the height | 3 continued. A sufficient geometric condition beyond boundary links
#title[A geometric way past separate levels]
With one level per component, Theorem A imposes a sharp restriction. There is more freedom if the heights vary on each individual Seifert manifold. The following sufficient condition does not use a group theorem.

#call[
  *Proposition 3.1.* Take embedded Seifert 3-manifolds $V_i subset X$ with $partial V_i=L_i$. Allow $V_i$ to meet $L_j$. Assume the sheets and their boundaries are transverse and there are no triple points. For each connected surface $C$ of intersection of two sheets, designate one of them, say $V_i$, to have smaller height along $C$. Suppose
  + $C$ is a properly embedded separating surface in $V_i$,
  + $C$ misses the boundary of the other sheet.

  Then $L$ is slice by ambient 2-surgeries alone on a filling by graphs.
]
Here a closed intersection surface is allowed. For a surface with boundary, the conditions mean that its whole boundary lies on the designated sheet's boundary. One can designate different sheets on different intersections of the same pair.

#sub[Proof]
Choose smooth functions $h_i:V_i -> [0,1)$ zero on the boundary, positive in the interior and increasing normally at the boundary. Arrange $h_i<h_j$ on each surface on which $V_i$ is designated. Indeed the surfaces on a given sheet are disjoint by the triple point assumption. Prescribe a small height on the designated side, using a boundary defining function near its boundary, and a larger constant on the other side. Interpolate away from these neighborhoods. Their graphs form a proper disjoint filling $Y$ in $X times I$.

On the interior of each graph the positive vertical direction is transverse and defines a push-off. Cut $V_i$ along all surfaces on which it has smaller height. Any loop in a cut piece can be moved to its interior. Its upward push-off can then be moved vertically to $X times {1}$ since every other sheet it meets in projection has smaller height. Thus its push-off contracts in the exterior.

The dual graph of the cut is a tree, since each cut is separating. By van Kampen the images of the fundamental groups of the pieces, transported along paths, generate $pi_1 V_i$. Hence *all* vertical push-offs are trivial. This section agrees with the preferred framing on loops because its own meridian coordinate is zero. Apply the disk argument of §3. #h(1fr)#qed

#small[The condition is sufficient. There is no assertion that every sphere link in $S^4$ admits such a system of sheets. The example on the next page forces the two height choices to occur in opposite directions.]

#pagebreak()
//@An explicit two-component example | 3 continued. A nonboundary link with separating intersections
#title[An example with both height orders]
In $S^4$ start with four disjoint standard 3-balls, labeled $a,A,b,B$. Run a tube from $A$ to $a$ through $b,B$, and a second from $B$ to $b$ through $a,A$. Multiply paths in traversal order. With positive crossings and the usual basings the transport words are $b B$ and $a A$. One can route the arcs between prescribed crossings in the complement of the balls and make them disjoint by general position. Take thin tubes.

#let diagram = "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 400 91'>
  <g stroke='#00665e' fill='#e3f2ef' stroke-width='1'>
    <circle cx='56' cy='46' r='20'/><circle cx='344' cy='46' r='20'/>
  </g>
  <g stroke='#ac5322' fill='#fbede3' stroke-width='1'>
    <circle cx='152' cy='46' r='20'/><circle cx='248' cy='46' r='20'/>
  </g>
  <g font-family='Libertinus Serif' font-size='14' font-style='italic' font-weight='bold' text-anchor='middle'>
    <text x='57' y='39' fill='#00665e'>A</text>
    <text x='152' y='60' fill='#ac5322'>b</text>
    <text x='248' y='60' fill='#ac5322'>B</text>
    <text x='343' y='39' fill='#00665e'>a</text>
  </g>
  <g stroke-width='2.5' stroke-linecap='round' fill='none'>
    <path d='M65 46 H335' stroke='#00665e'/>
    <path d='M248 38 C248 -4 351 -4 351 46 C351 89 49 89 49 46 C49 -4 152 -4 152 38' stroke='#ac5322'/>
  </g>
  <g fill='#00665e'><circle cx='65' cy='46' r='2.8'/><circle cx='335' cy='46' r='2.8'/><path d='M196 42 l10 4 -10 4z'/></g>
  <g fill='#ac5322'><circle cx='152' cy='38' r='2.8'/><circle cx='248' cy='38' r='2.8'/><path d='M204 74.25 l-10 4 10 4z'/></g>
</svg>"
#align(center)[#image(bytes(diagram), format:"svg", width: 89%, alt: "One arc runs from A through b and B to a. The other runs from B through a and A to b.")]

The two resulting 3-balls are individually embedded. Their four intersections are transverse disks, each a cross-section separating the tube on one side and interior to a ball on the other. Give the tube smaller height in every disk. Proposition 3.1 applies. One can also tie an arbitrary local 2-knot into either component using a Seifert manifold in a small separate ball. The separating disks persist and the new filling can require actual surgery.

#sub[Why the link cannot be a boundary link]
The initial sphere exterior has free group on four meridians with the indicated labels. The tube trace calculation gives the resulting group
$ G=chevron.l a,A,b,B ∣ A=(b B) a (b B)^(-1), quad B=(a A) b (a A)^(-1) chevron.r. $
If it were a boundary link there would be a homomorphism to $F_2$ inducing an isomorphism on abelianizations. Its image is free of rank two by abelianizing the factorization through the image. Thus we would have an epimorphism to a free group of rank two. Choose its basis so the abelianized images of $a,b$ are $s,t$ respectively.

Over $R=CC[s^(plus.minus 1),t^(plus.minus 1)]$ the two relator rows in the abelian cover, in the indicated column order, are
$ mat(-t^2, 1, -(1-s), -t (1-s); -(1-t), -s (1-t), -s^2, 1). $
An epimorphism as above induces a surjection $R^4 -> R^2$ killing these rows. Read each generator image as a chain in the abelian cover of the target bouquet. Relations lift to zero chains after free reduction, and words mapping to the basis give both basis edges.

Localize at $s=t=zeta$, where $zeta^2-zeta+1=0$. The kernel is a free direct summand of rank two, so the ideal of maximal minors must be principal, generated by the determinant in a kernel basis. Yet the rows become negatives there, so the ideal is proper. It contains $1+s t^2$ and $1+t s^2$ up to units, from the first and last column pairs. These are coprime since a common prime would divide $t-s$. Local knotting amalgamates a knot group along a meridian, so the same obstruction applies to the restriction to $G$. #h(1fr)#qed

#pagebreak()
//@A target group for surgery | 4. The marked surgery problem
#title[4   The marked surgery problem]
The following sufficient condition is the geometric part of Theorem C. Its hypotheses concern the exterior of the given link. There is no initial filling in the statement.

#call[
  *Proposition 4.1.* Suppose $phi:G->P$ is a homomorphism to a finitely presented group. Suppose the image normally generates $P$, $phi$ induces an isomorphism on $H_1$, and
  $ H_2(P;ZZ)=0, quad H_3(P;Ftwo)=0, quad H_4(P;ZZ)=0. $
  Then $L$ bounds disjoint smooth 3-balls in $X times I$. One can arrange that the ball exterior group is $P$ and that the inclusion induces $phi$ up to basing.
]

For $S^4$ compare #link(co+"#page=5")[Cochran, Theorem 3.6]. Here it is important to preserve the marking on $H_2(X)$. In particular, a filling in some 5-manifold bounded by $X$ does not by itself give a concordance inside $X times I$.

#sub[The surgery trace]
Attach 5-dimensional 3-handles to $X times I$ along the $L_i$ at the outgoing end. Their oriented normal bundles are trivial with a unique framing up to homotopy. Denote the trace by $T$ and the new closed 4-manifold by
$ Z=E_L union_(partial E_L) (⨆_i D^3 times S^1). $
Here each $S^2 times D^2$ is replaced along its boundary by $D^3 times S^1$. Van Kampen identifies $pi_1 Z$ with $G$. Use $phi$ to give a classifying map $c:Z -> B P$.

The projection on the old cylinder extends to $f_T:T -> X$ because the spheres are nullhomotopic by Hurewicz. On each handle the choice amounts to a nullhomotopy on a 3-disk. Write $f_Z$ for the outgoing restriction. The bundle
$ T T plus.o f_T^* T X $
is spin. Its second Stiefel-Whitney class restricts to zero over $X$, and $H^2(T,X;Ftwo)=0$ since there are only relative 3-handles. There is a unique spin structure up to isomorphism because $T$ is simply connected.

#sub[The marking we need]
We will choose the nullhomotopies so that $(Z,f_Z,c)$ is bordant to $(X,"id",*)$ with the same kind of spin structure, now over $X times B P$. We use the spin structure on $T Z plus.o f_Z^* T X$ obtained by splitting off the outgoing normal line. The incoming end has the unique spin structure on $T X plus.o T X$. The trace already gives the bordism after forgetting $c$. The next step addresses the interaction of $c$ with the map to $X$.

#pagebreak()
//@Bordism over the ambient manifold | 5. Removing the mixed bordism classes
#title[5   Removing the mixed bordism classes]
Write $h_(n)(B)$ for the bordism group of maps $(f,c):N^n -> X times B$ with a spin structure on $T N plus.o f^* T X$. This is a connective homology theory in $B$. Explicitly it is reduced spin bordism in degree $n+4$ of $"Th"(T X) ∧ B_(+)$, by transversality to the zero section. Write $h_j$ for its coefficients. We have $h_0=ZZ$, and $h_1$ is a quotient of $Omega_1^Spin=ZZ slash 2$ since every loop in $X$ contracts.

#sub[Detection by the meridian coordinates]
Map a bouquet $A=⋁_i S^1$ to $B P$ along the marked meridians and use the mapping cylinder for the pair. In the relative Atiyah-Hirzebruch spectral sequence
$ E^2_(r,s)=H_(r)(B P,A;h_s) ==> h_(r+s)(B P,A) $
all terms of total degree four vanish. Indeed integral relative homology is zero through degree two. The remaining terms are zero by the hypotheses on $H_3(P;Ftwo)$ and $H_4(P;ZZ)$. Thus $h_4(A) -> h_4(B P)$ is onto.

The splitting $h_4(A)=h_4 plus.o h_3^m$ is detected by forgetting $A$ and by the reduced projections to each circle. These projections extend over $B P$ by the dual basis of $H^1(P)$. Hence the same tests detect classes in $h_4(B P)$. The reduced circle class is given by the inverse image of a regular point, with its cooriented normal line split off.

#sub[Choosing the caps]
On $Z$ represent each circle coordinate by the map of §2, extended by projection on its own $D^3 times S^1$ and constantly on the others. Use a connected $V_i$ as fiber on the exterior. This can be done after discarding closed components by rebuilding the circle map from a bicollar of $V_i$. The capped fiber is $V_i union D^3$. Its map to $X$ on the cap is precisely the choice to be made on the corresponding handle. Concretely, on a collar inside each handle first shrink the attaching tube radially to its core in $X$. On the remaining $D^3 times D^2$ use the chosen nullhomotopy on the first factor. On each capped fiber this adds only a radial collar.

The spin data on $V_i$ are fixed by the old end. As in §3, choose interior surgeries changing $V_i$ into a ball. If $X$ is spin, use the induced spin structure and spin surgeries. Extend the map over the 2-handles of this abstract surgery trace using simple connectivity. If $X$ is nonspin, the two possible parities for extending the twisted spin structure are interchanged by adding a sphere pairing oddly with $w_2(X)$ to the chosen null disk. Thus in either case the trace carries the required structure.

Use the map of its final ball as the nullhomotopy, with the cap orientation opposite to that final boundary. This trace bounds the capped fiber, with the same spin data since the extension over a 3-ball is unique. This kills all $m$ tests independently. Forgetting $B P$ leaves a bordism via $T$, so the marked bordism exists.

#pagebreak()
//@Surgery away from the balls | 6. A simply connected cobordism with prescribed spheres
#title[6   Surgery away from the balls]
Take a connected marked bordism $W$ from $Z$ to $X$ as in §5. Make its map to $B P$ an isomorphism on fundamental groups by interior surgeries. First take connected sums with $S^1 times S^4$ mapping to any missing generators of $P$, constantly over $X$. The kernel of the resulting surjection is finitely normally generated since both groups are finitely presented. Kill normal generators by surgeries on embedded circles. Both maps extend, and one of the two stable framing choices on each circle extends the twisted spin structure.

#sub[Putting back the original link]
Glue $T$ to $W$ along $Z$, retaining the map to $X$ and the spin structure on the sum with the pulled-back tangent bundle. Denote the result by $(V,f)$. It has boundary $-X ⊔ X$ and $f$ restricts to the identity at both ends. The 3-handle cores with the old collars are the desired disjoint balls, so far in $V$. Their exterior is $W$ up to collars. Read in reverse, $T$ adds 2-handles along the meridians. Consequently
$ pi_1 V = 1, quad H_2(W) ->^iso H_2(V). $
The first assertion uses normal generation. The second uses the isomorphism $H_2(V,W) -> H_1(W)$ taking the relative handle basis to the meridian basis and the vanishing of $H_3(V,W)$.

#sub[Where to do middle-dimensional surgery]
Write $D=ker(f_*:H_2(V)->H_2(X))$. Either end splits $f_*$. Every class of $D$ is represented by a smooth embedded 2-sphere in the interior of $W$. Indeed $H_2(P)=0$ makes the Hurewicz map onto there by Hopf's exact sequence, and $2+2<5$. The composite sphere in $X$ is nullhomotopic. The oriented normal 3-plane bundle of the sphere in $V$ is classified by $w_2$. It is trivial since
$ w_2(V) = f^* w_2(X) $
and $w_2(S^2)=0$. Hence we may operate on it in $W$. The map to $X$ extends over the trace, as does the map on the exterior to $B P$. The twisted spin structure extends since the trace has a relative 3-handle. The exterior group is unchanged by codimension-three surgery, so the same argument is available after each step.

#call[
  What remains is to remove $D$ without moving the ends or the balls. Controlling its torsion matters. Merely choosing a basis over the rationals would not give an integral $h$-cobordism.
]

#pagebreak()
//@The integral surgery calculation | 6 continued. Torsion, free classes and the product
#title[The integral surgery calculation]
For a chosen sphere $S$ representing $x in D$, put $C=V without "int"(nu S)$. On $partial(nu S)=S^2 times S^2$ denote the normal fiber by $u$ and the framed parallel of $S$ by $v$. Use the same letters for their images. Excision and Mayer-Vietoris give
$ H_3(V) -> ZZ -> H_2(C) -> H_2(V) -> 0, $
$ H_2(V_"new") iso H_2(C) slash chevron.l v chevron.r. $
In the first sequence the left map takes intersection with $x$, and $1 in ZZ$ maps to $u$. In the second formula the inserted $D^3 times S^2$ retains the normal fiber and kills the parallel.

#sub[First remove torsion]
Take $x$ of order $d>1$. The intersection map vanishes, so $u$ has infinite order. Rationally $v=a u$ in $H_2(C;QQ)$ for some $a$. On the actual boundary the class $v-a u$ therefore belongs to the kernel of inclusion. This kernel is isotropic for the boundary intersection form. Indeed its Poincaré dual is the image of restriction from $H^2(C;QQ)$ and products of restrictions evaluate to zero on the total boundary. The class is supported on the new boundary component, on which its square is $plus.minus 2a$. Hence $a=0$.

It follows that $v$ is torsion. The torsion of $H_2(C)$ injects into that of $H_2(V)$ since the kernel is infinite cyclic, so $v$ has order $d$. Quotienting by it strictly decreases the order of the torsion subgroup. Repeat until no torsion remains. A new free generator at this stage causes no problem.

#sub[Then remove the free kernel]
Over $QQ$ the kernel of $H_2(partial V)-> H_2(V)$ is its own annihilator by the exact sequence of the pair and duality, so the image has rank $b_2(X)$. Both ends split $f_*$, so they have the same image and agree under the markings, first rationally and then integrally by torsion-freeness. Since $H_1(partial V)=0$, we have $H_2(V,partial V) iso D$. For a primitive generator $x$ in $D$, duality and the universal coefficient theorem provide a class in $H_3(V)$ meeting $x$ once. Now $u=0$ and the surgery removes exactly $chevron.l x chevron.r$. Iterate.

Each end induces homology isomorphisms through degree two, hence in every degree by relative duality at the opposite end. Simple connectivity gives an $h$-cobordism. For the inclusions $i_0,i_1$ of the two ends we have $f_* i_(0*)=f_* i_(1*)="id"$. The induced isometry $i_(1*)^(-1) i_(0*)$ is therefore the identity, so #link(kr+"#page=2")[Kreck's classification] gives a diffeomorphism to $X times I$ relative to the marked boundary. The balls in $V$ prove Proposition 4.1. #h(1fr)#qed

#pagebreak()
//@The nilpotent criterion | 6 continued. The nilpotent criterion and its applications
#title[Passing from nilpotent quotients to balls]
#sub[Completion of Theorem C]
Suppose all $j_q$ are isomorphisms. Put
$ R(G)=inter.big_(q>=1) gamma_q G, quad P=G slash R(G). $
The inverse image of $gamma_q P$ in $G$ is $gamma_q G$. Thus $P$ is residually nilpotent and its lower central quotients agree with those of $F$. This is a finitely generated parafree group. We use only the following group statement.

#call[
  *Group input.* A finitely generated parafree group $P$ is finitely presented, and $H_(r)(P;ZZ)=0$ for $r>=2$.
]
For the short proof use #link(ti+"#page=1")[Tursunbaev and Ignatev, Theorem 1.1] for zero $H_2$ and cohomological dimension at most two. Then #link(fs+"#page=24")[Fisher and Sánchez-Peralta, Corollary 4.9] gives coherence, in particular finite presentation. Appendix A supplies the needed statement by finite covers and ordered series.

The quotient is onto, and the meridians still give an integral basis on $H_1$. Universal coefficients give $H_3(P;Ftwo)=0$. Apply Proposition 4.1. Necessity was proved in §1. #h(1fr)#qed

#sub[Testing an initial filling]
The same nilpotent test on $Pi=pi_1 E_Y$ characterizes success in Theorem B. Necessity follows by composing the meridian map to $Pi$ with the epimorphism to the final ball group as in §1. Conversely set $K=R(Pi)$. The group input makes $Pi slash K$ finitely presented with zero second homology. Since $Pi$ is finitely generated, a finite presentation on the images of its generators gives finitely many normal generators for $K$ by lifting the relators. The five-term sequence gives $K=[Pi,K]$.

Every preferred push-off commutes with its meridian and has zero exponent in that meridian. In the common inverse limit of the free nilpotent quotients, the Magnus expansion embeds the limit into noncommuting integral power series by #link(mag)[the free-group dimension subgroup theorem]. A series commuting with $1+X_i$ involves only $X_i$. Indeed, in each homogeneous degree, comparison in $X_i f=f X_i$ forces every word to start with $X_i$, after which one cancels and inducts. Setting the other variables to zero gives $(1+X_i)^0=1$ for a preferred push-off. Hence these loops lie in $K$ and Theorem B applies.

#small[
  A simpler sufficient condition on the original link is that $pi_2(E_L)->H_2(X)$ be onto. Then Hopf gives $H_2(G)=0$ and Stallings gives the test. This covers $S^4$ immediately. If a target as in Proposition 4.1 is already available, the group input can be skipped altogether.
]

#pagebreak()
//@Definite forms | 7. Definite intersection forms force the nilpotent condition
#title[7   Definite intersection forms]
#call[
  *Lemma 7.1.* Let $Z$ be a connected closed oriented smooth 4-manifold with definite real intersection form and $H_1(Z)=ZZ^m$. Loops giving an integral homology basis induce isomorphisms from the free group on those loops on every lower central quotient.
]

Choose closed real 1-forms $alpha_i$ with dual periods and any skew-Hermitian $N times N$ matrices $B_i$. On the trivial bundle start with $A_1=-sum_i alpha_i B_i$. We construct a formal connection $A(t)=sum_(r>=1) t^r A_r$ of zero curvature, with each $A_r$ skew-Hermitian. Only finite truncations will be used.

#sub[Why the obstruction vanishes]
Assume the curvature of the partial sum through degree $r-1$ starts in degree $r>=2$. Write $F=d A+A ∧ A=t^r C+ O(t^(r+1))$. The Bianchi identity gives $d C=0$. The identity
$ tr(F ∧ F)=d tr(A ∧ d A+2/3 A ∧ A ∧ A) $
on the trivial bundle gives $integral_Z tr(C ∧ C)=0$ by taking degree $2r$. Use an orthonormal real basis of the skew-Hermitian matrices for $-tr(B B')$, writing $C=sum_a C_a e_a$. Then
$ sum_a chevron.l [C_a] union [C_a],[Z] chevron.r =0. $
Every summand has the same weak sign, so $[C_a]=0$ for all $a$. Choose $d A_r=-C$ to continue. The argument uses neither convergence nor a moduli-space regularity theorem.

#sub[From holonomy to integral quotients]
Modulo $t^q$, flat parallel transport gives a representation of $pi_1 Z$ into matrices congruent to the identity modulo $t$. To see this, solve the transport equation coefficient by coefficient. In a fixed-endpoint path homotopy, the derivative of endpoint transport is an integral of the curvature evaluated on the two parameter directions, conjugated by partial transports and multiplied by the endpoint transport. This follows by differentiating the equation and commuting the two covariant derivatives. The integral vanishes modulo $t^q$. Choose the concatenation convention giving the #box[$i$th] loop image $1+t B_i+O(t^2)$. Commutators add filtration degrees, so $gamma_q$ maps to the identity.

If $w in F$ lies outside $gamma_q F$, the first nonconstant homogeneous part $p$ of its Magnus expansion has degree $d<q$ by #link(mag)[Chen, Fox and Lyndon]. For some $N$ and skew-Hermitian tuple, $p(B_1,...,B_m)!=0$. Indeed left concatenation on the words of length at most $d$, truncated at length $d$, detects $p$ on the empty word. A complex polynomial vanishing on the real form $frak(u)(N)^m$ vanishes on all complex matrices by complexification. The coefficient at $t^d$ in the holonomy of $w$ is exactly $p(B_1,...,B_m)$. This proves injectivity, and surjectivity follows as in §1. #h(1fr)#qed

#pagebreak()
//@Examples and limits | 8. Winding a tube around a local sphere
#title[8   Winding a tube around a local sphere]
The surgery manifold $Z$ of §4 has $H_1(Z)=ZZ^m$ and the intersection form of $X$. Indeed the new solid pieces carry the same $H_1$ as the gluing tubes. Their boundary 2-spheres already vanish in $H_2(E_L)$ by §1. Mayer-Vietoris gives $H_2(E_L) iso H_2(Z)$ and intersections can be computed in $E_L$. Lemma 7.1 and Theorem C thus prove the definite case of Theorem D, including $b_2(X)=0$.

#sub[Two individually unknotted spheres]
Suppose $A subset X$ is a smooth sphere of square zero with $[A]!=0$ of divisibility $d>=1$. Take parallel copies $A_+,A_-$ with opposite orientations. Put a standard sphere $U$ in a separate ball, with meridian $x$. For $J=pi_1(X without (A_+ union A_-))$ the Thom sequence gives
$ H_1(J)=ZZ^2 slash chevron.l (d,-d) chevron.r $
in the oriented meridians $z_+,z_-$. Adding $U$ gives $J ast chevron.l x chevron.r$. Choose basings from the two ends of a short product arc so its transport word is trivial. Replace it by an embedded arc with an excursion around $U$ of word $x^k$, for $k>=1$. Join the copies by an oriented tube along it to obtain $S_k$.

Ignoring $U$, the new arc is homotopic to the short one rel ends in the complement of the two copies, hence isotopic by general position for a one-parameter family of arcs in dimension four. Use the untwisted tube transported by this isotopy and shrink its radius to miss $U$. The short tube gives the boundary of $(A without "int" D^2) times I$. Thus $S_k$ itself bounds a 3-ball when $U$ is ignored.

#sub[The calculation in nilpotency class two]
The exterior trace of adding the tube has a 2-handle, and its reverse has a 3-handle. Hence the sole new relation is $z_+=x^k z_- x^(-k)$ up to the choice of sign of $k$. In the class-two quotient these meridians differ by a central element, so commute. They generate the image of $J$ by §1. That image therefore factors through $J_ab$. Substitution in the displayed abelianization leaves precisely $[x,z_-]^(k d)=1$ in the free class-two group on $x,z_-$. Conversely these assignments define a map to that presented group. The commutator subgroup of the free class-two group on two letters is infinite cyclic, generated by their commutator. Thus for $G_k=pi_1(X without (U ⊔ S_k))$ we have
$ gamma_2 G_k slash gamma_3 G_k iso ZZ slash (k d) ZZ. $
These distinguish the links even in integral homology cobordisms. End exteriors include by homology isomorphisms by excision and Thom, so Hopf and Stallings identify their nilpotent quotients. #h(1fr)#qed

#small[Take a fiber in either oriented $S^2$-bundle over $S^2$. Compare #link(ms+"#page=1")[Miller and Stees, Theorem 1.4]. We do not assume that every indefinite smooth $X$ contains such a sphere.]

#pagebreak()
//@Essential spheres / a direct construction | 9. A geometric induction for essential spheres
#title[9   An induction for essential spheres]
We now drop the nullhomology assumption. The next statement is a direct multicomponent variant of the ambient surgery argument. It does not use the group input.

#call[
  *Theorem E.* Suppose $L^0$ and $L^1$ are ordered links of $m$ oriented spheres in $X$ with matching homology classes $a_i=[L_i^0]=[L_i^1]$. Suppose, after a common reordering, that $a_1,...,a_(m-1)$ form a basis of a direct summand of $H_2(X;ZZ)$. Then the links are smoothly concordant. No condition on $a_m$ is needed beyond the stated homology equality.
]

#sub[Constructing one cylinder at a time]
Put $M=X times I$. Suppose we have found disjoint concordances $C_i$ for $i<=j$ whose common exterior $M_j$ is simply connected. Start with $M_0=M$. The map $H_2(M_j) -> H_2(M)$ is injective by the relative Thom sequence, since $H_1(⨆_(i<=j) C_i)=0$. Choose the tubes small enough to miss all remaining end spheres.

For the next pair let $S$ be the oriented difference of the end spheres in $partial M_j$. Its class vanishes in $H_2(M_j)$. Hence its boundary Poincaré dual in $H^2(partial M_j)$ extends over $M_j$, by the exact sequence of the pair and duality. Choose a complex line bundle with this extended first Chern class. On the boundary it admits a transverse section with zero set exactly $S$, by the normal disk construction. Extend the section transversely, keeping the collar fixed. Discard closed components and join components by tubes if necessary. This gives a connected oriented 3-manifold with the two prescribed boundary spheres.

Apply the single-component surgery lemma on the next page to obtain a cylinder $C_(j+1)$ whose exterior in $M_j$ has cyclic fundamental group. After rounding, this is $M_(j+1)$. Its first homology is the cokernel of
$ H_2(X) -> ZZ^(j+1), quad b |-> (b dot a_1,..., b dot a_(j+1)), $
by the Thom sequence in $M$ for the whole collection of cylinders. If $j+1<m$, this map is onto by the direct summand hypothesis and unimodularity. The cyclic group is therefore trivial and we may continue. After the last cylinder we no longer require simple connectivity. #h(1fr)#qed

#small[For two components it suffices for one common class to be primitive and nonzero. In $S^4$, after the first cylinder the exterior has first homology $ZZ$, so this induction has no second step.]

#pagebreak()
//@Essential spheres / normal framings | 9 continued. The single-component surgery lemma
#title[The single-component surgery lemma]
#call[
  In a compact simply connected oriented smooth 5-manifold $M$, a connected oriented proper 3-manifold $Y$ with two sphere boundary components can be changed by interior ambient surgeries to a cylinder with cyclic exterior group.
]
The exterior group is normally generated by one meridian. Impose its commutation with each generator by self-tubes as on page 5. The group becomes cyclic. Every attaching loop in $Y$ has a null push-off, by adjusting the winding in the normal circle. If $w_2(M)$ is nonzero on an integral class of the exterior, Hopf and $H_2(pi_1 E_Y)=0$ give a sphere there. Tubing to it allows either surgery parity.

#sub[Choosing compatible directions in the remaining case]
Suppose $w_2(M)$ annihilates the integral classes from the exterior. Write $b= "PD"[Y] in H^2(M;ZZ)$, and let $d>=0$ generate the image of evaluation by $b$. The Thom sequence identifies the exterior group with $ZZ slash d ZZ$ and the image of exterior second homology with $ker b$. If $d=0$, $M$ is spin by simple connectivity. The preferred normal framing of §3 then applies.

If $d>0$, write $b=d c$ and choose a complex line $D$ with $c_1(D)=c$. Since $w_2(M)$ vanishes on $ker b$, the universal coefficient theorem gives $w_2(M)=epsilon c mod 2$ for some $epsilon in {0,1}$. Fix a spin structure on $T M plus.o D^epsilon$. The bundle $D^d$ admits a section with transverse zero set $Y$, identifying the normal plane with $D^d |_Y$. The notation $D^r$ in this lemma denotes tensor powers of a complex line. On the exterior the #box[$d$th] roots of its unit section form a cyclic cover detecting a meridian, hence the entire exterior group.

On an attaching circle choose a unit frame $a$ of $D$ and push off in the direction $a^d$. The push-off lifts closed to this cover and so contracts in the exterior. A root extends over its spanning disk, giving the required extension of $a^epsilon$ there. Use a tubular model in which the section is the normal coordinate.

To induce a fixed spin structure on $T Y$, split off $(D^d plus.o D^epsilon)|_Y$. If $d+epsilon$ is even, the circle action with these weights lifts to the spin group, so all frames $(a^d,a^epsilon)$ induce its natural spin structure. If odd, the summand is spin since $Y$ is an oriented 3-manifold. Choose its spin structure and adjust the winding of $a$ on each circle to agree. One turn changes the stable frame parity by $d+epsilon$.

The disk framing test of §3 now applies with the extended auxiliary plane split off. Cap both spheres, apply the dual spin surgery presentation away from the caps, and remove them to obtain $S^2 times I$. Ambient 2-surgeries keep the cyclic group. #h(1fr)#qed

#pagebreak()
//@Group input / finite covers | A.1. Finite covers and a bouquet
#title[Appendix A   The group input]
This appendix proves the statement on page 12 without invoking the strong parafree conjecture as a theorem. The proof follows the strategy of #link(ti+"#page=3")[Tursunbaev and Ignatev, §§3-4]. The ordered series argument adapts #link(os+"#page=11")[Okun and Schreve, §§5-7]. We give a direct matrix argument for this application using solvable quotients, then use finite graphs in place of crossed homomorphisms. This is a group-theoretic proof.

#sub[A.1   The cover comparison]
Let $P$ be finitely generated and parafree of rank $m$. Lift an abelianization basis to $X_0=(u_1,...,u_m)$. The induced maps from free nilpotent quotients are onto as in §1 and are isomorphisms by Hopficity of finitely generated nilpotent groups. Thus $X_0$ generates an embedded free group $F$. Ranks zero and one give the trivial and infinite cyclic groups respectively, so take $m>=2$.

Fix a prime $p$ and put $k=Fp$. The group $P$ is residually $p$. Indeed a nontrivial element survives in some free nilpotent quotient. The Magnus expansion truncated at that class embeds this quotient in the units with constant term one. Reduce coefficients modulo a sufficiently high power of $p$ to separate the element in a finite $p$-group. Every map from $F$ to a finite $p$-group extends uniquely to $P$ since the target is nilpotent.

Starting with $W_0=P$ and $D_0=F$, iterate the operation $H |-> H^p [H,H]$. This gives characteristic towers with finite $p$-power indices. The iteration terminates in every finite $p$-group. Passing through a common nilpotent quotient gives
$ F slash D_i iso P slash W_i, quad D_i=F inter W_i, quad
  D_i slash D_(i+s) iso W_i slash W_(i+s). $
Abelianization modulo $p^s$ in the last pair gives the same groups as for $D_i,W_i$, since the deeper terms map into $p^s$ multiples. By Schreier and the structure theorem, $(W_i)_ab$ has no $p$-torsion and has rank
$ a_i=1+[P:W_i](m-1). $

If $T$ is normal of finite $p$-power index in $W_i$, then $T^p [T,T]$ contains a deeper tower term. The same applies in $D_i$. Comparing subgroups in that common quotient shows that $D_i$ maps onto $W_i slash T$ and
$ H_1(D_i inter T;k) ->^iso H_1(T;k). $
The isomorphism respects deck actions, since representatives for the quotient can be chosen in $D_i$.

#pagebreak()
//@Group input / matrix inversion | A.2. Division rings from solvable quotients
#title[A.2   A matrix in a finite cover]
For a homomorphism $chi:H->ZZ$, let $setN_(chi)(H)$ be the ring of formal sums over $k$ on $H$ with finite support in every region $chi <= c$. Multiplication is convolution. We need the following special case of the argument behind #link(os+"#page=14")[Orders and fibering, Theorem 7.1].

#call[
  *Matrix lemma.* Let $U_0$ be a square matrix over $k[P]$ whose augmentation is invertible. For some $W=W_n$ and integral character $xi$ on $W$, the matrix of right multiplication by $U_0$ in a left $k[W]$ coset basis is invertible over both $setN_(xi)(W)$ and $setN_(-xi)(W)$.
]
Use $K_0=P$ and $K_(i+1)=ker(W_i -> H_1(W_i;QQ))$. These are normal in $P$. They satisfy $K_(i+1) subset.eq W_(i+1)$ by A.1 and $K_(i+1) subset.eq K_i$ since $W_i slash K_i$ is free abelian. Both $W_i slash K_i$ and $A_i=K_i slash K_(i+1)$ are finite-rank free abelian. The chain is residual and conjugation on $A_i$ factors through $P slash W_i$.

#sub[Division rings for the tower]
The quotient $P slash K_l$ admits a finite series with free abelian factors. Its group ring is an Ore domain. To see this, adjoining an infinite cyclic quotient gives a skew Laurent ring, which embeds in the skew Laurent ring over the previous fraction division ring. The latter admits left and right fractions by polynomial division. Clearing the finitely many coefficient denominators on each side gives the Ore conditions for the original ring. Refine each free abelian step into cyclic ones. The same proof works for crossed products of a division ring by a finite-rank free abelian group. In such a product a basis element acts on the coefficient ring by conjugation. Multiplying two basis elements gives a unit times the basis element labeled by their sum.

In a nonprincipal ultraproduct of $Frac(k[P slash K_l])$ over $l$, the ring $k[P]$ embeds by residuality. Concretely, computations are termwise, with equality on a set in the ultrafilter. Every nonzero class has a termwise inverse there. Let $Delta_j$ be the division subring generated by $k[K_j]$. Then
$ Delta_j = Frac(Delta_(j+1) ast A_j). $
Here $ast$ is a crossed product, using the conjugation and factor set of coset lifts. Distinct lifts are independent over $Delta_(j+1)$. Any finite relation uses finitely many rational expressions in elements of $k[K_(j+1)]$. Evaluate them at almost every $l>j+1$ in the ultrafilter and clear common left denominators from $k[K_(j+1) slash K_l]$. The lifts have disjoint cosets in the group ring at that level, so every coefficient is zero. The fraction division ring of this crossed product contains $k[K_j]$, proving equality.

#pagebreak()
//@Group input / leading terms | A.3. The residual chain separates leading terms
#title[A.3   Leading terms in the tower]
#sub[Augmentation detects invertibility here]
The image of $U_0$ is invertible over every $Frac(k[P slash K_l])$. Induct starting with the augmentation at $l=0$. For an extension with kernel $A=A_(l-1)$ suppose instead there is a nonzero left kernel row. Clear left denominators. In a coset basis with coefficients on the left in $k[A]$, take the smallest augmentation-ideal order $d$ among the nonzero coefficients. It exists since the Laurent polynomial ring $k[A]$ is separated for powers of its augmentation ideal $I$.

Pass to $I^d slash I^(d+1)$ in each coefficient. Right multiplication by group elements permutes the cosets as in the quotient. Its extra factors from $A$ now act trivially, since $a-1 in I$ for $a in A$. Taking a $k$-linear coordinate nonzero on the initial row contradicts injectivity at level $l-1$. This proves the claim. Thus $U_0$ is invertible in the ultraproduct and already over $Delta_0$ by elimination over a division ring.

#sub[Finite choices of order]
On each $A_j$ choose a translation-invariant total order. Keep its reverse and all conjugates of both under $P$, a finite collection at each level. For any of these orders expand $Delta_j$ in the Malcev-Neumann series division ring over $Delta_(j+1)$, with well-ordered support on $A_j$. The expansion exists by A.2 and #link(os+"#page=6")[the ordered series theorem]. A nonzero series has an inverse whose coefficients are obtained by products, sums, conjugations and the inverse of the leading coefficient, by expanding a geometric series after removing the leading term.

For $j<=n$ define successively $R_(n,n)=k[K_n]$ and $R_(j,n) subset.eq Delta_j$ for $j<n$ by requiring that *for every retained order* all coefficients lie in $R_(j+1,n)$. These are rings invariant under conjugation by $P$. This follows by descending induction using the factor sets in the group rings and the closure of our order choices under conjugation. They increase with $n$.

For nonzero $z in R_(0,n)$, collect its leading coefficients for all the chosen orders, and repeat down to level $n$. This produces a finite set of nonzero group-ring elements. Choose $l>=n$ separating the finitely many terms of each of them modulo $K_l$. At depth $l$ every iterated leading coefficient is a scalar times a single group element. These are units. Applying the inverse expansion successively back up gives $z^(-1) in R_(0,l)$. The union is therefore $Delta_0$. In particular all entries of $U_0^(-1)$ lie in a common $R_(0,n)$.

#pagebreak()
//@Group input / one character | A.4. A single character for both signs
#title[A.4   A single character for both signs]
Increase $n$ if necessary so $n>=1$. Put $W=W_n$, $B=W slash K_n$, and choose representatives $s_h$ of the cosets $W s_h$ in $P$. Write $U$ for the matrix of right multiplication by $U_0$ in this basis.

#sub[Reading the coefficients in the cover]
Expand each entry of $s_h U_0^(-1)$ down the tower, using one order at each level. This gives coefficients in $k[K_n]$ on $P slash K_n$, with well-ordered support in the lexicographic order. Compare $g,h$ by the sign of $g h^(-1)$ in its first nonzero successive quotient. The order is right invariant. Indeed one expands with coefficients on the left, so terms with the same outer coset are compared by their lower coordinates after canceling the common representative on the right.

Expansion commutes with right multiplication by a group element. At each stage it translates outer cosets and right multiplies each coefficient by a single element in the next subgroup. Iterating proves the assertion, including the section factors. After collecting the terms in each $W s_h$, the resulting matrices thus give a left inverse of $U$ over the ordered series ring $Delta_n ((B))$ with its inherited twisting. Here we used $U_0^(-1) U_0=1$, where the right factor is finite. Restricting to a coset and right translating preserves well-ordering.

The group $B$ is free abelian, so the induced order on it is two-sided. The series ring above is a division ring and the square matrix $U$ has an inverse over its division subring $Frac(Delta_n ast B)$ by elimination. In particular the series already obtained are expansions of fractions. For each entry write a single fraction with finite numerator and denominator. Its support lies in a finite union of translates of the monoid generated by finitely many strictly positive elements of $B$. This follows by extracting the leading denominator term and expanding its inverse geometrically. The actual coefficients are in $k[K_n]$ by the preceding paragraph.

#sub[Choosing the height]
Repeat with every order reversed. The order on $B$ reverses as well. Collect all positive monoid generators from the first calculation and the negatives of all generators from the second. One integral functional on $B$ is strictly positive on this finite list. Otherwise zero lies in its convex hull, giving a nonempty sum of positive elements equal to zero by taking a rational convex combination and clearing denominators. The empty list imposes no constraint.

Pull this functional back to $xi$ on $W$. Bounded height in either indicated direction allows only finitely many monoid sums and each coefficient has finite support. The two expansions are therefore inverses over $setN_(plus.minus xi)(W)$. This proves the matrix lemma. #h(1fr)#qed

#pagebreak()
//@Group input / the character | A.5. A generating set adapted to the character
#title[A.5   Adapting the generators]
Complete $X_0$ to a generating tuple $(X_0,Y_0)$ of $P$. If $Y_0$ is empty then $P=F$ and we are done. Otherwise choose one relation for each additional letter, with exponent-sum matrix the identity on $Y_0$. This is possible by correcting the letter by a word on $X_0$ with the same abelianization and then by a product of commutators.

A word read from the identity gives a row over $k[P]$ of signed edge counts. Crossing an edge $g -> g z$ contributes $g$ in column $z$, while traversing that edge in reverse contributes $-g$. Let $U_0$ be the $Y_0$ block for the chosen relations. Its augmentation is the identity. Take $W=W_n$ and $xi$ from the matrix lemma.

#sub[An integral character primitive on the free subgroup]
The two inverses survive changing $xi$ to $chi=L xi+psi$ for any fixed $psi:W -> ZZ$ and all sufficiently large positive integers $L$. Truncate each inverse to a finite matrix $C$ with both errors $1-C U$ and $1-U C$ supported at strictly positive heights in its chosen sign. This is possible since $U$ is finite. The strict inequalities persist and geometric series restore the inverses.

Let $u,v$ be the first two generators of $F$ and $d=p^n$. Then $u^d,v^d in D_n$, and the $u,v$ coordinates on $P$ restricted to $W$ are divisible by $d$. Write $beta_u,beta_v$ for the divided characters. If $xi(v^d)=0$, take $psi=beta_v$. Otherwise take $psi=beta_u$ and choose $L$ divisible by $abs(xi(v^d))$. Then $L xi(u^d)+1$ and $L xi(v^d)$ are coprime. Hence $chi(D_n)=ZZ$.

#sub[Rewriting in the finite cover]
The coset graph on the $X_0$ letters is connected by A.1. Collapse a spanning tree there. This gives a free basis of $D_n$ of size $a=a_n$ and $b=[P:W] abs(Y_0)$ additional letters. Lift each chosen relation at every vertex and rewrite using the tree. Its block on the additional letters is exactly $U$ in the tree coset basis. An edge starting at $g$ over a vertex with tree representative $s$ has coefficient $g s^(-1)$, exactly the coordinate in restriction of scalars.

By Nielsen moves use a basis $x=(t,x_1,...,x_(a-1))$ of $D_n$ with $chi(t)=1$, $chi(x_j)=0$. Right multiply the additional letters by powers of $t$ to obtain $y=(y_1,...,y_b)$ of height zero. Neither change alters the additional edge counts. Denote the full rows by $(V,U)$.

#pagebreak()
//@Group input / the row identity | A.6. Why all relations obey the row identity
#title[A.6   Controlling all relations]
For any relation on $(x,y)$ in $W$, let $(r,s)$ be its row of edge counts over $k[W]$. We claim that even for relations outside our chosen list,
$ r = s U^(-1) V quad "in both" quad setN_(plus.minus chi)(W). $

#sub[The identity in finite covers]
Let $Q$ be a finite $p$-group quotient of $W$ with kernel $T$. Take the directed Cayley graph at that quotient with all the given letters. Its chain module $E$ has a submodule $E_x$ on the $x$-edges. Let $R$ be spanned by the lifts of all relations at all vertices. The $x$-subgraph is connected. Its cycle space is $H_1(D_n inter T;k)$ because $x$ freely generates $D_n$. The cycle space of the full graph modulo $R$ is $H_1(T;k)$ by attaching the relation cells.

By A.1 the map between these spaces is an isomorphism. Hence $E=E_x plus.o R$. Indeed every chain has the same boundary as some $x$-chain, and the remaining cycle is an $x$-cycle modulo $R$. Projecting to $E_x$ along $R$ gives a $k[Q]$-linear map represented on rows by a column of blocks $mat(1; C)$, with $C$ the image matrix of the $y$-edges. Thus
$ V+U C=0, quad r+s C=0. $
The augmentation of $U$ is invertible since $U_0$ was invertible over the group algebra of $P slash W$, a finite $p$-group. In both statements one uses the nilpotent augmentation ideal of a finite $p$-group in characteristic $p$. More explicitly, augmenting $U$ gives the regular representation of $U_0$ evaluated on $P slash W$. Inverting modulo the nilpotent ideal suffices since a finite geometric series corrects each inverse. Thus $U$ is invertible over $k[Q]$ and $r=s U^(-1) V$ there.

#sub[Recovering the height]
Fix $Q$ and send $w$ to $overline(w) T_0^(chi(w))$ over $k[Q][T_0^(plus.minus 1)]$. Applying the preceding calculation to the image in $Q times ZZ slash p^l$ gives the identity modulo $(T_0-1)^(p^l)$ for all $l$. Under the regular matrix representation, the determinant of the transformed $U$ is nonzero at $T_0=1$. Clear it. A Laurent polynomial divisible by every such power vanishes. Thus the identity holds over $k(T_0)$ and in its expansions at both zero and infinity.

The two Novikov inverses map to those respective expansions by uniqueness. Every height has finite support, so finite $p$-quotients separate its coefficients by residuality. This proves the claim. #h(1fr)#qed

#pagebreak()
//@Group input / the cyclic cover | A.7. Splitting off the generators at large heights
#title[A.7   The cyclic cover]
Write $N=ker chi$ and $z_l=t^l z t^(-l)$ for $z$ among the $x_j,y_i$. These indexed elements generate $N$ by rewriting words. We show that there are finite intervals $I subset.eq J$ in $ZZ$ with
$ N=B ast F(x_(j,l) ∣ l in.not J), quad
  B=chevron.l y_(i,l) (l in I), x_(j,l) (l in J) chevron.r. $

#sub[Reducing the indices of the extra generators]
In $setN_(-chi)(W)$ truncate the #box[$i$th] row of $U^(-1)$ to a finite row $c$ such that $e_i-c U$ has strictly negative heights. Subtracting the combination $c(V,U)$ of cycles from the edge for $y_i$ preserves its boundary, so the chain
$ (-c V,e_i-c U) quad "has boundary" quad y_i-1. $
Let $H$ be generated by all $x_(j,l)$ and the $y_(i,l)$ with $l<0$. Project vertices $u t^l$, $u in N$, to the cosets $u H$. Every edge in the chain has equal projected endpoints. This is automatic for $t$-edges and follows from $z_l in H$ for the others. Consequently $y_i H=H$. The same reasoning with the opposite inverse uses only positive $y$-indices.

By finiteness of the resulting words there is $d>=1$ such that each $y_i$ can use just the $y$-indices $[-d,-1]$ or just $[1,d]$, as well as arbitrary indexed $x$-letters. Translating and reducing inward leaves only $y$-indices in $I=[-d,d]$.

#sub[Why the remaining outer letters are free]
Choose $e>=0$ so that the positive-direction expansion of $U^(-1)V$ has heights at least $-e$ and the other has heights at most $e$. For any relation in the reduced generators, its $y$-counts in $W$ have heights in $I$. By A.6 its $x$-counts have heights in $J=[-d-e,d+e]$. At a height $l$ the $x_j$-count is exactly the signed count of $x_(j,l)$ in the Cayley graph of $N$, multiplied on the right by $t^l$.

Collapse the connected cosets of $B$ in that graph, keeping each outer edge separately. Every closed path lifts after inserting paths in the cosets. Its signed count on each retained edge is zero over $k$. A simple cycle would violate this, so the graph is a tree. A reduced free-product word using an outer letter gives a path without backtracking, since a reversal would require inverse letters separated by the identity in $B$. The path cannot close, which proves injectivity of the displayed free product map. #h(1fr)#qed

#pagebreak()
//@Group input / the free kernel | A.8. Free factors and the normalizer obstruction
#title[A.8   Why the kernel is free]
#sub[A normalizer obstruction from cyclic covers]
Suppose a nontrivial finitely generated subgroup $C subset.eq N$ is normalized by $v in W$ with $chi(v)!=0$. Choose the largest $j>=n$ for which $C subset.eq W_j$, using residuality. Pick $c in C without W_(j+1)$ and replace $v$ by a positive power lying in $W_j$. The image of $c$ in $H_1(W_j;k)$ is nonzero. Divide $chi$ on $W_j$ by the positive generator of its image to give an epimorphism $lambda:W_j -> ZZ$.

For $l>=1$ put $T_l=ker(W_j ->^lambda ZZ -> ZZ slash p^l)$ and $Q_l=W_j slash T_l$. The isomorphism of A.1 identifies $H_1(T_l;k)$ with the cycle space of a $Q_l$-cover of a bouquet, inside $k[Q_l]^(a_j)$. Projection to base homology applies augmentation to every coordinate. Thus some coordinate of the cycle of $c$ is a unit, since
$ k[Q_l] iso k[z] slash (z-1)^(p^l). $
All translates of this cycle by distinct powers of $overline(v)$ in $Q_l$ are linearly independent, as seen in the unit coordinate. Their number tends to infinity since $lambda(v)!=0$.

On the other hand $C subset.eq T_l$ for all $l$, and all of those translates come from $H_1(C;k)$ since $v$ normalizes $C$. Its dimension is bounded by the number of generators of $C$, a contradiction. This argument applies without any index or finite presentation assumption on $C$.

#sub[Removing the noncyclic factors]
Apply Grushko's theorem to the finitely generated factor $B$ of A.7. Then $N$ is a free product of a free group and finitely many noncyclic freely indecomposable factors $C_1,...,C_r$. There is no torsion since $P$ is residually torsion-free nilpotent. Kurosh's subgroup theorem places the image of each $C_i$ under an automorphism inside a conjugate of some $C_j$. For clarity, if an automorphism maps $C_i$ into a conjugate of $C_j$, its inverse maps $C_j$ into a conjugate of a factor $C_l$. Then $C_i$ is contained in a conjugate of $C_l$. Malnormality forces this conjugate to equal $C_i$, so the initial inclusion was equality. Thus conjugation by $t$ permutes their conjugacy classes.

If $r>0$, some $t^q$ with $q>0$ takes $C_1$ to $u C_1 u^(-1)$ for $u in N$. Then $u^(-1)t^q$ normalizes $C_1$ and has height $q$, contradicting the cyclic-cover argument. Consequently both $B$ and $N$ are free. #h(1fr)#qed

#pagebreak()
//@Group input / transfer | A.9. Finite presentation and integral homology
#title[A.9   Finite presentation and transfer]
#sub[Eliminating infinitely many generators]
The splitting $W=N ⋊ chevron.l t chevron.r$ yields a presentation with stable letter $t$, a free basis $C$ of $B$, and the letters $x_(j,l)$ outside $J=[l_0,h_0]$. The relations prescribe the action of conjugation by $t$ on this free basis of $N$. In either infinite tail, consecutive letters satisfy
$ t x_(j,l) t^(-1)=x_(j,l+1) quad "when" quad l,l+1 in.not J. $
Keep just $x_(j,h_0+1)$ on the right and $x_(j,l_0-1)$ on the left for each $j$. Replace all further letters by the corresponding conjugates. This leaves only the relations on $C$ and the ones taking the last left letters into $B$. The substitutions and their inclusions give inverse homomorphisms of the presented groups, so $W$ is finitely presented.

For completeness, choose a finitely generated free group mapping onto $P$. The preimage of $W$ is a finite-index free subgroup of finite rank. The common kernel is finitely normally generated in this subgroup since $W$ is finitely presented. The same elements normally generate it in the original free group. This proves finite presentation of $P$.

#sub[Homology of the cyclic extension]
Set $Lambda=QQ[T,T^(-1)]$ and $M=H_1(N;QQ)$, with $T$ acting by conjugation by $t$. It is finitely generated over $Lambda$ by the images of the $x_j,y_i$. The $a-1$ classes of the $x_j$ are independent over $Lambda$. Indeed any Laurent relation may be shifted entirely outside $J$, where independence follows from A.7. On the other hand
$ dim_QQ M slash (T-1)M=dim_QQ H_1(W;QQ)-1=a-1. $
Over this principal ideal domain the dimension on the left is the module rank plus the dimension of $ker(T-1)$. Each free summand contributes one to the dimension. A cyclic torsion summand contributes one precisely if its annihilator vanishes at $T=1$, in which case its invariant space also has dimension one. Thus the kernel is zero. Since $N$ is free, $H_1(N;ZZ)$ is torsion-free, and its invariant subgroup is also zero.

The homology sequence of the mapping torus, or the spectral sequence for the extension by $ZZ$, now gives $H_2(W;ZZ)=0$ and $H_(r)(W;ZZ)=0$ for $r>2$. Transfer to $W$ followed by inclusion is multiplication by #box[$[P:W]$]. Therefore this index annihilates $H_(r)(P;ZZ)$ for $r>=2$. Apply the construction for $p=2$ and $p=3$. The two indices are coprime, so all these groups vanish. This completes the group input. #h(1fr)#qed

#pagebreak()
//@References and proof dependencies | References and proof dependencies
#title[References and proof dependencies]
#let bib(id,body) = block(above: 8pt, below: 6pt)[
  #set text(size: 11.75pt)
  #set par(leading: .59em, justify: false)
  #grid(columns: (36pt, 1fr),
    text(font: sans, size: 10.7pt, fill: teal, weight: "semibold")[#id], body)
]
#sub[Geometric inputs and comparisons]
#bib[Su][Nathan S. Sunukjian, #link(su+"#page=9")[_Surfaces in 4-manifolds: Concordance, isotopy, and surgery_], IMRN (2015), §§4-6. We use the exterior handle calculation, especially Proposition 4.1. Theorem 6.1 concerns connected surfaces.]
#bib[He][Simeon Hellsten, #link("https://arxiv.org/pdf/2601.22152#page=50")[_Cobordism and Concordance of Surfaces in 4-Manifolds_], arXiv:2601.22152, Remark 8.14 and Corollary 8.15. The remark identifies a framing error in Su, Proposition 5.1. In §§3 and 9 we specify the push-off directions and give the oriented argument directly.]
#bib[Ka][Steve J. Kaplan, #link(ka)[_Constructing framed 4-manifolds with given almost framed boundaries_], Trans. Amer. Math. Soc. 254 (1979). For the relative spin-surgery statement see also #link(su+"#page=14")[Su, Lemma 5.4].]
#bib[Co][Tim Cochran, #link("https://doi.org/10.2307/1999487")[_Slice links in $S^4$_], Trans. Amer. Math. Soc. 285 (1984), 389-401. Compare #link(co+"#page=3")[§3] and #link(co+"#page=6")[§4]. The operation in §5 of that paper uses a different ambient filling from the product required here.]
#bib[Kr][Matthias Kreck, #link(kr+"#page=2")[_$h$-cobordisms between 1-connected 4-manifolds_], Geom. Topol. 5 (2001), 1-6. The marked isometry is essential to the application on page 11.]
#bib[KLPT][Daniel Kasprowski, Markus Land, Mark Powell and Peter Teichner, #link("https://arxiv.org/pdf/1511.01172#page=7")[_Stable classification of 4-manifolds with 3-manifold fundamental groups_], §2. Background on Thom spectra and the bordism spectral sequence. The low-dimensional calculation in §5 above is given directly.]
#bib[LW][Jiayong Li and Jordan Alan Watts, #link(sm+"#page=2")[_The orientation-preserving diffeomorphism group of $S^2$ deforms to $"SO"(3)$ smoothly_], Theorem 1.5.]
#bib[MS][Maggie Miller and Ryan Stees, #link(ms)[_Non-concordant 2-links in simply-connected 4-manifolds_], arXiv:2610.38979v1, Theorem 1.4. The examples in §8 above use a separate tube construction.]

#sub[Groups and lower central quotients]
#bib[St][John Stallings, #link(st)[_Homology and central series of groups_], J. Algebra 2 (1965), Theorem 3.4, integral case.]
#bib[CFL][K. T. Chen, R. H. Fox and R. C. Lyndon, #link(mag)[_Free differential calculus, IV. The quotient groups of the lower central series_], Ann. of Math. 68 (1958).]
#bib[TI][Artur Tursunbaev and Egor Ignatev, #link(ti)[_The Strong Parafree Conjecture and the Baumslag-Mikhailov Problem_], arXiv:2612.22867v1, 14 December 2026. Theorem 1.1 gives the short path. §§3-4 are the source of the free-kernel argument in Appendix A.]
#bib[FS][Sam P. Fisher and Pablo Sánchez-Peralta, #link(fs+"#page=24")[_Coherent RFRS groups_], arXiv:2603.16763v1, Corollary 4.9. Used in the short proof of finite presentation.]
#bib[OS][Boris Okun and Kevin Schreve, #link(os)[_Orders and fibering_], arXiv:2403.16102v3, §§2 and 5-7. The ordered series and leading coefficient arguments in A.2-A.4 follow their approach.]
