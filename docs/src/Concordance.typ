// Typeset the mathematics with Typst. build.py adds the running heads and page numbers.
#set document(title: "Smooth concordance of 2-links in the 4-sphere", date: none)
#set page(paper: "a4", margin: (x: 27mm, top: 24mm, bottom: 24mm))
#let ink = rgb("#182939")
#let accent = rgb("#09665f")
#let muted = rgb("#3e5865")
#let hair = rgb("#b5cdc9")
#let body-sans = ("Source Sans 3", "Segoe UI", "Arial")
#set text(font: "Libertinus Serif", size: 11.8pt, fill: ink, lang: "en", hyphenate: false)
#set par(justify: true, leading: .62em, spacing: 1.1em)
#set math.equation(numbering: none)
#show math.equation.where(block: true): set block(above: .68em, below: .68em)
#show link: set text(fill: accent)
#show raw: set text(font: "DejaVu Sans Mono", size: .82em, fill: accent)
#let mast(s) = {
  block(above: 0pt, below: 13pt)[#text(font: body-sans, weight: "semibold", size: 22pt, tracking: -.25pt)[#s]]
}
#let sec(num, title) = block(above: 13pt, below: 6pt, sticky: true)[
  #text(font: body-sans, size: 14.2pt, weight: "semibold")[#text(fill: accent)[#num]#h(8pt)#title]
]
#let lead(t) = text(fill: accent, weight: "bold")[#t]
#let note(body) = block(width: 100%, stroke: (left: 1.7pt + accent), inset: (left: 11pt, y: 1pt),
   above: 10pt, below: 11pt)[
  #set par(justify: false, leading: .53em)
  #body
]
#let small(body) = block(above: 9pt,below: 7pt)[
  #set text(size: 10.5pt, fill: muted)
  #set par(leading: .5em, justify: false)
  #body
]
#let iso = $≅$
#let twoheadrightarrow = $↠$
#let hookrightarrow = $↪$
#let rtimes = $⋊$
#let ast = $∗$
#let cd = math.op("cd")
#let subhead(title) = block(above: 12pt, below: 5pt, sticky: true)[#text(font: body-sans, size: 13.8pt, weight: "semibold")[#title]]
#let supp = math.op("supp")
#let ab = math.upright("ab")
#let coker = math.op("coker")
#let Fp = $bb(F)_p$
#let Diff = math.op("Diff")
#let SO = math.op("SO")
#let calN = math.cal("N")
#let adj = math.op("adj")
#let c = "https://scispace.com/pdf/slice-links-in-3b2dbvcz4s.pdf"
#let ti = "https://arxiv.org/pdf/2612.22867v1"
#let fh = "https://arxiv.org/pdf/math/9905209"
#let fs = "https://arxiv.org/pdf/2603.16763v1"
#let os = "https://arxiv.org/pdf/2403.16102v3"
#let st = "https://doi.org/10.1016/0021-8693(65)90017-7"
#let hirsch = "https://virtualmath1.stanford.edu/~ralph/math215b/Hirsch.pdf"
#let jz = "https://link.springer.com/article/10.1007/s00029-021-00691-w"
#let smale = "https://arxiv.org/pdf/0912.2877"
#let ms = "https://arxiv.org/pdf/2610.38979"
#let k3 = "https://math.berkeley.edu/sites/default/files/surv-295-ruberman-watermarked-author-pdf.pdf"

#mast[Smooth concordance of 2-links in the 4-sphere]
#text(font: body-sans, size: 15.5pt, weight: "semibold", fill: accent)[Paper dependency list]
#v(2pt)
#let dep(code,source,body) = block(above: 10.4pt, below: 8pt)[
  #set text(size: 11.6pt)
  #set par(leading: .55em, justify: false)
  #grid(columns: (35pt, 1fr),
    text(font: body-sans, weight: "semibold", fill: accent, size: 10.9pt)[#code],
    [*#source* #linebreak()#body])
]
#note[
  The two short proofs cite Tursunbaev and Ignatev (TI). The Lean proof derives TI's Theorem 1.1 from JZ and OS and proves finite presentation directly. See page 10 for the remaining hypotheses.
]
#subhead[Common inputs]
#dep[S][#link(st)[Stallings (1965), Theorem 3.4.]][_Homology and central series of groups._ The integral theorem identifies the nilpotent quotients of the complement group $G$ with those of a free group. Thus #box[$P=G \/ (inter.big_n gamma_n G)$] is finitely generated and parafree.]
#dep[TI][#link(ti+"#page=1")[Tursunbaev and Ignatev (2026), Theorem 1.1, p. 1.]][_The Strong Parafree Conjecture and the Baumslag-Mikhailov Problem._ The first assertion gives $H_2(P;ZZ)=0$ and $cd_ZZ P <= 2$. In particular $H_3(P;ZZ\/2)$ and $H_4(P;ZZ)$ vanish. Route B also uses its second assertion.]
#subhead[Choose one route for finite presentation]
#dep[A · FS][#link(fs+"#page=24")[Fisher and Sánchez-Peralta (2026), Corollary 4.9, p. 24.]][_Coherent RFRS groups._ The first assertion of TI and this corollary imply coherence of $P$. Since $P$ is finitely generated, it is finitely presented.]
#dep[B · FH][#link(fh+"#page=2")[Feighn and Handel (1999), Theorem 1.1.]][_Mapping tori of free group automorphisms are coherent._ TI also supplies a finite-index subgroup $W$ of $P$ mapping onto $ZZ$ with free kernel. FH gives coherence of $W$ even when the kernel has infinite rank. Finite presentation passes from $W$ to $P$.]
#subhead[Common geometric conclusion]
#dep[C][#link(c+"#page=2")[Cochran (1984), §2, p. 390] and #link(c+"#page=5")[Theorem 3.6, p. 393.]][_Slice links in $S^4$._ The quotient map is surjective. The weight, abelianization, finite presentation and homology checks imply smooth sliceness. See also #link(c+"#page=9")[pp. 397-398] for the proposed quotient.]
#dep[DT][#link(smale+"#page=2")[Li and Watts, Theorem 1.5] and #link(hirsch+"#page=195")[Hirsch, ch. 8, Theorems 1.3 and 3.1.]][Extend the sphere parametrizations across the fillings, identify a single inner ball with a standard ball and glue along a fixed ordered unlink.]
#subhead[Reading guide]
#small[
  *Pages 2-3* give the short proof. *Pages 4-9* examine the group argument in TI, §§3-4, using #link(jz)[Jaikin-Zapirain, Corollary 1.3] (JZ) and #link(os+"#page=14")[Okun and Schreve, the claim in the proof of Theorem 7.1] (OS). #box[*Page 10*] gives the bibliography, the original questions (Q) and the scope of the Lean checks.
]

#pagebreak()
#mast[The complement and its parafree quotient]
#note[
  *Conditional conclusion.* Assume #link(ti)[TI, Theorem 1.1]. Fix $m >= 2$. Every smooth link of $m$ 2-spheres in $S^4$ is smoothly slice in the standard $D^5$. Any two such links are smoothly concordant, even with their given component labels and parametrizations.
]

#lead[Question.] The slicing problem appears as #link(k3+"#page=222")[Kirby Problem 4.40] and in #link(ms+"#page=1")[Miller and Stees, Question 1.3]. Here we also specify both endpoint embeddings.

For ordered embeddings $f^0,f^1 : union.big.sq_(i=1)^m S^2 hookrightarrow S^4$, the goal is a smooth proper embedding
$ A : (union.big.sq_(i=1)^m S^2) times [0,1] hookrightarrow S^4 times [0,1], quad
  A(x,j) = (f^j (x),j) quad (j = 0,1). $
Here $I=[0,1]$. The cylinders will have product collars. Their height need not agree with the parameter between the two ends.

#sec[1][The group of the complement]
For a single link write $L = union_i L_i$, $X = S^4 without L$, $G = pi_1(X)$, and $F = F_m$. The complement deformation retracts onto the compact exterior. In particular, $G$ is finitely generated. Alexander duality and the Hopf exact sequence give
$ H_1(X; ZZ) iso ZZ^m, quad H_2(X; ZZ) = 0, quad H_2(X; ZZ) twoheadrightarrow H_2(G; ZZ). $
Choose based meridians $mu_i$. Each normal 2-plane bundle is trivial since its Euler number is the self-intersection in $S^4$, hence zero. Gluing back the $S^2 times D^2$ neighborhoods kills the normal closure of the meridians by van Kampen, leaving the trivial group. Their classes thus generate $G_ab iso ZZ^m$ and form an integral basis. The homomorphism $j : F -> G$ defined by the meridians induces an isomorphism on $H_1$ and a surjection on $H_2$.

Put $gamma_1 G = G$ and $gamma_(n+1) G = [gamma_n G, G]$. The integral #link(st)[Stallings theorem (S, Theorem 3.4)] gives isomorphisms $F \/ gamma_n F -> G \/ gamma_n G$ for all $n >= 1$. Consider the discrete quotient
$ R = inter.big_(n>=1) gamma_n G, quad q : G twoheadrightarrow P = G \/ R. $
Since $q$ is onto, $gamma_n P = q(gamma_n G)$. Its preimage is $gamma_n G$ because $R subset.eq gamma_n G$. Consequently
$ inter.big_n gamma_n P = 1, quad F \/ gamma_n F iso P \/ gamma_n P. $
These are exactly the two requirements for $P$ to be *parafree of rank $m$*. The group $P$ is finitely generated. Its weight, the smallest size of a normal generating set, is $m$. Indeed, the $q(mu_i)$ normally generate it and $P_ab iso ZZ^m$ gives the lower bound.

#small[This is the quotient proposed by Cochran in #link(c+"#page=9")[§4, pp. 397-398]. It is the image of $G$ in the inverse limit of its nilpotent quotients. Replacing the image by the entire inverse limit would lose the argument for finite generation.]

#pagebreak()
#mast[From the quotient to a concordance]

#sec[2][Checking Cochran's criterion]
The first assertion of #link(ti)[Tursunbaev and Ignatev, Theorem 1.1] gives
$ H_2(P; ZZ) = 0, quad cd_ZZ P <= 2. $
The dimension bound gives a projective resolution of the trivial module of length at most two. Tensoring to compute homology gives $H_n (P; M)=0$ for every coefficient module $M$ and $n>2$. In particular $H_3(P; ZZ\/2)=H_4(P; ZZ)=0$.

#lead[Route A.] By #link(fs+"#page=24")[Fisher and Sánchez-Peralta, Corollary 4.9], the displayed conclusions imply that $P$ is coherent. This means every finitely generated subgroup is finitely presented. Apply this to $P$ itself.

#lead[Route B.] Since $P_ab iso ZZ^m$, $P$ is nontrivial. The second assertion of TI gives a finite-index subgroup $W$ mapping onto $ZZ$ with free kernel. The map splits, so $W$ is a mapping torus of an automorphism of a possibly infinite-rank free group. By #link(fh+"#page=2")[Feighn and Handel, Theorem 1.1], $W$ is coherent. It is finitely generated by Schreier's lemma, hence finitely presented.

To see the finite extension step, take a finite-rank free group mapping onto $P$. The preimage of $W$ is free of finite rank by Schreier. Its surjection onto $W$ has finitely normally generated kernel since $W$ is finitely presented. The same elements normally generate the kernel in the original free group, since the two kernels are the same set.

#lead[Conclusion of either route.] By #link(c+"#page=2")[Cochran, §2], finite presentation, weight $m$, $P_ab iso ZZ^m$ and vanishing integral $H_2$ make $P$ a higher-dimensional $m$-component link group. The image of $q$ is all of $P$. The two higher homology groups vanish, so #link(c+"#page=5")[Cochran, Theorem 3.6] gives disjoint smooth proper 3-balls bounded by the components of $L$ in $D^5$.

#sec[3][Prescribing the two ends exactly]
Parametrize the fillings by $d_i : D^3 hookrightarrow D^5$ with the given boundary maps. Each diffeomorphism of $S^2$ extends over $D^3$ by the smooth form of Smale's theorem in #link(smale+"#page=2")[Li and Watts, Theorem 1.5]. After a possible reflection, use an isotopy to a rotation in a collar and extend the rotation linearly. Straighten the fillings in collars of the outer boundary.

Fix a model oriented 5-ball made by joining $m$ round 5-balls by 1-handles along a tree, smoothing corners away from the equatorial 3-balls. Their boundary spheres form a fixed parametrized unlink. Embed this model in the interior of $D^5$. On its equators use $u mapsto d_i (epsilon u)$, extending by small oriented normal charts. Join their disjoint chart balls with thin tubes along disjoint arcs missing the fillings. General position applies since $1+3<5$. The model meets the fillings exactly in these smaller 3-balls.

Fix once and for all an oriented identification of the model with $D^5$. By #link(hirsch+"#page=195")[the disk theorem and isotopy extension], the parametrized inner ball can be moved to a fixed round ball with the chosen parametrization by an ambient isotopy fixed near the outer boundary. Its exterior is $S^4 times I$. The punctured fillings $d_i (r x)$, $epsilon <= r <= 1$, give disjoint cylinders. Both links now have the same ordered, parametrized unlink at the inner end. Straighten collars, reverse the second family's cylinders and glue. The result has the required endpoint maps and disjoint interiors. #h(1fr)$square.filled$

#pagebreak()
#mast[Appendix · An explicit finite presentation]
#text(font: body-sans, fill: muted, size: 11.2pt)[A second way to verify the hypotheses on the group $P$]

This appendix checks the group input without invoking coherence. The finite-index construction and the idea of isolating free generators far out in a cyclic cover are due to #link(ti+"#page=3")[Tursunbaev and Ignatev, §§3-4]. We give a verification for the particular group of §1 using covering graphs, a Laurent polynomial argument and a count of cells. It shares the main ideas of their proof.

#sec[A.1][The finite cover needed for the calculation]
Fix a prime $p$. We will obtain a normal subgroup $W$ of $p$-power index in $P$, with $a = dim_QQ H_1(W; QQ)$, and a splitting $W = N rtimes chevron.l t chevron.r$ where $chevron.l t chevron.r iso ZZ$. There will be elements $x_1,...,x_(a-1)$ of $N$, a finite interval $J = [l,h] inter ZZ$ and a finite-rank free subgroup $B$ of $N$ such that
$ x_(j,n) = t^n x_j t^(-n), quad
  N = B ast F(x_(j,n) ∣ 1 <= j < a, n in.not J). $
Here $ast$ denotes free product, and the $x_(j,n)$ with $n in J$ belong to $B$. Sections B through E below justify this description. First we spell out what it implies.

#sec[A.2][Eliminating the infinite families of generators]
Choose a basis $C$ of $B$, of size $b_0$. Call the generators with $n in.not J$ the outer letters. A presentation for $W$ has $t$, $C$ and all the outer letters as generators, with $t z t^(-1) = alpha(z)$ for each basis element $z$ of $N$. Here $alpha$ is conjugation by $t$, written in the indicated basis. Keep the $a-1$ letters $u_j = x_(j,h+1)$. In the $b_0$ relations for $z in C$, make the substitutions
$ x_(j,n) mapsto cases(
  t^(n-l) x_(j,l) t^(l-n) & "if " n<l comma,
  t^(n-h-1) u_j t^(h+1-n) & "if " n>h.
) $
Use a word in $C$ for $x_(j,l)$. To check the presentation, define maps in both directions. The substitutions respect every shift relation, including the one at $l-1$, so they define a map from the original presentation to the finite one. The inclusion of the retained generators is its inverse by those same shift relations.

#lead[Homology.] There are $a+b_0$ generators and $b_0$ relators. The one-vertex presentation complex has first Betti number $a$, so its cellular boundary in degree two has rank $b_0$ and is injective over $ZZ$. The Hopf surjection gives $H_2(W;ZZ)=0$. Since both $N$ and $W\/N$ are free, the extension spectral sequence has only columns and rows 0 and 1. Thus $H_i (W;M)=0$ for $i>2$ for every $W$-module $M$.

Take $p=2$ and $p=3$. Transfer followed by projection multiplies homology with trivial coefficients by the index. Each index thus annihilates $H_2(P;ZZ)$, $H_3(P;ZZ\/2)$ and $H_4(P;ZZ)$. The indices are coprime, so all three groups vanish. Either cover gives finite presentation by the finite extension argument on page 3.

#pagebreak()
#mast[A cover selected by a character]
#sec[B.1][Comparison with a bouquet in finite covers]
Write $k = Fp$. By §1, the meridians in $P$ generate a copy of $F$ since free groups are residually nilpotent. Every finite $p$-group is nilpotent, so restriction along $F subset.eq P$ induces a bijection on maps to each such group. Moreover $P$ is residually $p$. Indeed its separating free nilpotent quotients are finitely generated torsion-free nilpotent groups, which embed in integral unitriangular groups and can be reduced modulo powers of $p$.

From $W_0=P$ and $D_0=F$ construct two towers by iterating $A mapsto A^p [A,A]$. The terms are characteristic of finite $p$-power index. For either group every finite $p$-group quotient kills a sufficiently late term, since the same iteration terminates on that quotient. The isomorphisms of §1 also identify corresponding finite stages
$ F \/ D_i iso P \/ W_i, quad D_i = F inter W_i, quad
  D_i \/ D_(i+s) iso W_i \/ W_(i+s). $
Indeed, one can apply the iteration after first dividing by any common lower central term deep enough to lie in both kernels. Abelianizing the last pair modulo $p^s$ gives identical groups for all $s$, since the $s$th iterate maps into the $p^s$ multiples in the abelianization. By Schreier's formula and the structure theorem, $(W_i)_ab$ has no $p$-torsion and its rank is
$ a_i = 1 + [P : W_i](m-1). $

#lead[Cover comparison.] For every normal $V$ of $p$-power index in $W_i$ the inclusion gives
$ H_1(D_i inter V; k) iso H_1(V;k). $
In fact $V^p [V,V]$ contains a sufficiently deep tower term because the quotient of $W_i$ by this characteristic subgroup of $V$ is a finite $p$-group. Do the same on the free side and pass to a common finite stage. There the subgroups match, as do their mod-$p$ abelianizations. In particular $D_i$ maps onto every finite $p$-quotient of $W_i$.

#sec[B.2][An invertible relative boundary]
Complete the meridians $X$ to a finite generating list $(X,Y)$ for $P$, with $s = |Y|$. If $s=0$, take $W=P=F$ and let $t$ be the first meridian. The kernel of the corresponding coordinate projection is freely generated by the conjugates of the other meridians by $t^n$ for $n in ZZ$. These are the non-tree edges in the cyclic cover of the bouquet. Taking $J = {0}$ gives §A.1. Otherwise choose $s$ relators with exponent-sum matrix $I_s$ on $Y$. To construct one, correct a letter of $Y$ by a word on $X$ with the same abelianization, then by a product of commutators.

A word read from the identity defines a row of signed edge counts in the Cayley graph. An edge from $g$ to $g z$ contributes $g$ in column $z$, and traversal in reverse contributes $-g$. Let $U_0$ be the $Y$ block for the chosen relators over $k[P]$. Its augmentation is $I_s$. The rank comparison of #link(jz)[Jaikin-Zapirain, Corollary 1.3], implies $U_0$ is invertible over the universal division ring since $P$ is residually torsion-free nilpotent.

#pagebreak()
#mast[Invertibility in both directions]
#sec[B.3][The choice of subgroup]
For a character $xi: W -> ZZ$ write $calN_xi$ for formal sums over $k$ on $W$ with only finitely many supported elements in each half-space $xi <= c$. Set $K_0=P$ and
$ K_(i+1) = ker (W_i -> H_1(W_i; QQ)) subset.eq W_(i+1). $
The inclusion uses the absence of $p$-torsion in $(W_i)_ab$. Both chains are normal and residual. Also $K_i \/ K_(i+1)$ and $W_i \/ K_i$ are finite-rank free abelian, being subgroups of $W_i \/ K_(i+1)$ and, for $i>0$, $W_(i-1) \/ K_i$, respectively.

Use the claim in the proof of #link(os+"#page=14")[Okun and Schreve, Theorem 7.1] on the entries of $U_0^(-1)$. The chains just checked satisfy their Theorem 6.3(1). Their proof selects a term $W = W_i$ of this chain and a character $xi$ on $W$. The restricted matrix $U$ of right multiplication by $U_0$ in a left $k[W]$ coset basis is then invertible in both $calN_(plus.minus xi)$. More explicitly, their Theorem 5.1 puts the inverse entries in $R_i^0$ for a common $i$. This ring contains $k[P]$, so include all left products by the chosen coset representatives at the same stage before selecting the character. This provides all entries of the restricted inverse. Only the finite matrix is used here.

#sec[B.4][Making the free subgroup map onto the integers]
The two inverses persist for $chi = L xi + psi$ with $psi$ fixed and $L$ a sufficiently large positive integer. Indeed, truncation of each inverse gives a finite matrix $C$ with both #box[$I-U C$] and #box[$I-C U$] supported at strictly positive heights for the corresponding sign. A finite set of strict inequalities persists, and geometric series supply two-sided inverses.

Put $d = p^i$. For the first two meridians $u,v$, the powers $u^d, v^d$ lie in $D_i$. The two meridian coordinate maps on $P$ restrict to multiples of $d$ on $W$ by construction. Divide by $d$ and call the resulting characters $beta_u,beta_v$. If $c=xi(v^d)=0$ take $psi=beta_v$. Otherwise use $psi=beta_u$ and take $L$ divisible by $|c|$. Then $L xi(u^d)+1$ is coprime to $L c$. Thus $chi(D_i)=ZZ$ in either case.

Since $F$ maps onto $P \/ W$, choose a spanning tree in the $X$-part of the coset graph. Collapsing it gives a free basis of $D_i$ and $b=s[P:W]$ further generators from $Y$. Rewriting each chosen relator at every vertex gives precisely $U$ in those $b$ columns. An edge starting in coset $w$ at group element $g$ carries coefficient $g s_w^(-1) in W$, where $s_w$ is the tree representative. These are the coordinates of the restricted matrix.

Change the free basis by Nielsen moves to $x=(t,x_1,...,x_(a-1))$, $a=a_i$, with $chi(t)=1$ and $chi(x_j)=0$. Right multiply each further generator by a power of $t$ to give $y=(y_1,...,y_b)$ of height zero. These changes preserve the $y$ block. Write $(V,U)$ for the resulting rows.

#pagebreak()
#mast[Controlling every relation]
#sec[C.1][A projection in a finite graph]
In this section write $(r,s)$ for the edge-count row of any relation on $(x,y)$ in $W$. Here $r$ records the $x$-edges, $s$ the $y$-edges. We need the identity
$ r = s U^(-1) V quad "in both" quad calN_chi "and" calN_(-chi). $
The point is that the relation may be unrelated to our finite list. We verify the identity by a Laurent polynomial argument.

Let $rho: W twoheadrightarrow Q$ be any finite $p$-group quotient, with kernel $T$. Take the graph on $Q$ with directed edges for all generators. Let $E$ be its space of 1-chains over $k$, $E_x$ the subspace of $x$-edges, and $R$ the span of the lifts of all relations from every vertex. There is a decomposition of left $k[Q]$-modules
$ E = E_x plus.o R. $
Indeed the $x$-subgraph is connected by §B.1. With 2-cells for all relations attached, the fundamental group of the covering complex is $T$. Its $x$-subgraph is a covering of a bouquet on the free basis of $D_i$ and has fundamental group $D_i inter T$, so §B.1 says that its first homology maps isomorphically to that of the complex. Every chain can be closed by adding $x$-edges. Every cycle differs from an $x$-cycle by a boundary. Finally no nonzero $x$-cycle is a boundary. This proves the decomposition without a semisimplicity assumption.

Project onto $E_x$ along $R$. The projection is the identity on $x$-edges and has some matrix $C$ on $y$-edges. As every lifted relation projects to zero, over $k[Q]$ one has
$ V + U C = 0, quad r + s C = 0. $

#sec[C.2][Retaining the height]
Apply this calculation to the image of $g mapsto (rho(g), chi(g) mod p^e)$ for each $e$. Include its group algebra in that of $Q times (ZZ \/ p^e)$. Equivalently, substitute $g mapsto rho(g) z^(chi(g))$ and work modulo #box[$z^(p^e)-1$]. Represent $k[Q]$ faithfully by its regular matrices. The ordinary block matrices over $k[z^(plus.minus 1)]$ therefore satisfy
$ det(U) r - s adj(U) V = 0 quad (mod z^(p^e)-1). $
Indeed, multiplying $V+U C=0$ by $adj(U)$ eliminates $C$ from the second equality. A fixed Laurent polynomial divisible by every #box[$z^(p^e)-1$] is zero, so the displayed identity holds before reduction.

The substitutions extend to the two Laurent series fields, in $z$ and $z^(-1)$ respectively. The specialized $U$ is invertible there by §§B.3 and B.4, so its determinant is nonzero. Divide to obtain the desired identity after each substitution. At each fixed height only finitely many group elements occur, and a finite $p$-quotient separates them since $W$ is residually $p$. Hence the identity holds coefficient by coefficient in both original rings.

#pagebreak()
#mast[The kernel in the cyclic cover]
#sec[D.1][A finite interval for the extra generators]
Let $N=ker chi$. The equation $chi(t)=1$ gives $W = N rtimes chevron.l t chevron.r$. Moving all powers of $t$ to the right shows that $N$ is generated by $z_n = t^n z t^(-n)$ for $z$ among the $x_j$ and $y_nu$. Write $S$ for the subgroup generated by every $x_(j,n)$ and the $y_(nu,n)$ with $n<0$. Fix $nu$ and truncate row $e_nu U^(-1)$ in $calN_(-chi)$ to a finite row $c$ so that every term of $e_nu - c U$ has negative height. For the column $partial$ with entries $g-1$ on the generating list $(x,y)$,
$ y_nu - 1 = (-c V, e_nu - c U) partial, $
since $(V,U) partial=0$ by telescoping along each closed path. Send $u t^n$ with $u in N$ linearly to the basis element $u S$ of $k[N\/S]$ on left cosets. All $t$-terms cancel. A term $u t^n (z-1)$ vanishes whenever $z_n in S$. Thus the right side maps to zero, giving $y_nu in S$.

The opposite sign gives an expression with only positive $y$ indices. Choose $d>=1$ bounding the absolute values of all $y$ indices in these finitely many expressions. Translate a negative-index expression to shorten an index above $d$, and a positive one to shorten an index below $-d$. Induction leaves only $y$ indices in the integer interval $I_0=[-d,d] inter ZZ$.

#sec[D.2][The other generators split off freely]
For any relation on the remaining letters, expand each indexed letter back in $W$. The $y$ row $s$ has heights in $I_0$ because each indexed letter starts and ends at height zero. The entries of $U^(-1)V$ have heights bounded below in $calN_chi$ and above in $calN_(-chi)$. Section C therefore bounds all heights of $r$ in a fixed finite interval $J$ containing $I_0$, independent of the relation. In column $x_j$, the coefficient of $t^n$ in $k[W]=plus.o.big_n k[N]t^n$ counts the traversals of the indexed $x_(j,n)$ edges, with basepoints in $N$. For $n in.not J$ this count vanishes at each basepoint.

Let $B$ be generated by the $x$ letters in $J$ and the $y$ letters in $I_0$. Make a graph with vertices $g B$ and one oriented edge $(g,j,n)$ from $g B$ to $g x_(j,n) B$ for each $g in N$, $n in.not J$. It is connected. A simple cycle, including a loop or two parallel edges, gives a relation by inserting words from $B$ between successive edges and at the end. It traverses one particular edge exactly once, with coefficient $1$ or $-1$ in $k$, contradicting the vanishing count even in characteristic two. Thus the graph is a tree.

A reduced word in $B ast F(x_(j,n) ∣ n in.not J)$ involving an outer letter traces a path with no backtracking. Immediate reversal would require inverse consecutive outer letters with the identity of $B$ between them. Such a path cannot close, proving the splitting in §A.1.

#pagebreak()
#mast[Why the finite part is free]
#sec[E.1][The normalizer test in cyclic covers]
We show that a nontrivial finitely generated subgroup $C subset.eq N$ cannot be normalized by an element $v in W$ of nonzero height. Suppose it were. Choose the last $j>=i$ with $C subset.eq W_j$. There is such a $j$ by residuality. An element $c in C without W_(j+1)$ has nonzero class in $H_1(W_j;k)$. Take a positive power of $v$ lying in $W_j$, still denoted $v$. Divide $chi$ on $W_j$ by the positive generator of its image to get an epimorphism $lambda: W_j -> ZZ$ with $lambda(v) != 0$.

For each $e$ take $T_e = ker (W_j ->^lambda ZZ -> ZZ\/p^e)$ and write $Q_e = W_j \/ T_e$. By §B.1,
$ H_1(T_e;k) iso H_1(D_j inter T_e;k). $
This comparison respects the $Q_e$ action. Representatives can be chosen in $D_j$ and conjugating by a different lift changes the action only by an inner automorphism of the kernel. The right side is the cycle space of the corresponding cover of a bouquet on a basis of $D_j$, inside $k[Q_e]^(a_j)$. The projection to the base graph applies augmentation to each coordinate.

As $C subset.eq T_e$, the class of $c$ gives a cycle. Its projection is nonzero by construction and the comparison in the base. Some coordinate has nonzero augmentation, hence is a unit because $k[Q_e] iso k[z] \/ (z-1)^(p^e)$ and augmentation evaluates at $z=1$. All distinct translates of this cycle by the cyclic subgroup generated by the image of $v$ are linearly independent, as seen in that coordinate. Their number is the order of $lambda(v)$ modulo $p^e$, which tends to infinity.

But every translate lies in the image of $H_1(C;k)$, since $v$ normalizes $C$. The dimension of this space is bounded by a fixed number of generators of $C$. This contradiction proves the test.

#sec[E.2][Removing the nonfree factors]
Apply Grushko's theorem to the finitely generated group $B$. Together with §D, this expresses $N$ as the free product of a free group and finitely many noncyclic freely indecomposable factors $C_1,...,C_r$. By the Kurosh subgroup theorem an automorphism must send each such factor into a conjugate of one of them. For clarity, cyclic factors are infinite because $P$ is residually torsion-free nilpotent. Write $alpha(C_i) subset.eq g C_j g^(-1)$ and apply the same argument to $alpha^(-1)(C_j)$. Then $C_i$ is contained in a conjugate of some $C_k$. In a free product this forces $k=i$ and that conjugate to equal $C_i$. All inclusions were therefore equalities.

Conjugation by $t$ thus permutes these finitely many conjugacy classes. If $r>0$, some positive power $t^q$ takes $C_1$ to $u C_1 u^(-1)$ for $u in N$. Then $u^(-1)t^q$ normalizes $C_1$ and has nonzero height. Section E.1 rules this out. It follows that $B$ is free, as asserted in §A.1. This completes the group calculation. #h(1fr)$square.filled$

#pagebreak()
#mast[References and formal verification]

#subhead[The short proof]
#let bib(tag,body) = block(above: 7pt,below: 6pt)[
  #set text(size: 10.95pt)
  #set par(leading: .52em, justify: false)
  #grid(columns: (34pt, 1fr), [#text(font: body-sans, weight: "semibold", fill: accent)[#tag]], [#body])
]
#bib[C][Tim Cochran, #link("https://doi.org/10.2307/1999487")[_Slice links in $S^4$_], Trans. Amer. Math. Soc. *285* (1984), 389-401. See #link(c+"#page=2")[§2], #link(c+"#page=5")[Theorem 3.6] and #link(c+"#page=9")[pp. 397-398].]
#bib[S][John Stallings, #link(st)[_Homology and central series of groups_], J. Algebra *2* (1965), 170-181. Theorem 3.4, integral case, applied to a homomorphism from a free group.]
#bib[TI][Artur Tursunbaev and Egor Ignatev, #link(ti)[_The Strong Parafree Conjecture and the Baumslag-Mikhailov Problem_], arXiv:2612.22867v1, 14 December 2026. Theorem 1.1 and §§3-4. The short proof relies on this recent preprint.]
#bib[FH][Mark Feighn and Michael Handel, #link("https://annals.math.princeton.edu/articles/12500")[_Mapping tori of free group automorphisms are coherent_], Ann. of Math. *149* (1999), 1061-1077. #link(fh+"#page=2")[Theorem 1.1] includes infinite rank.]
#bib[FS][Sam P. Fisher and Pablo Sánchez-Peralta, with an appendix by Marco Linton, #link(fs+"#page=24")[_Coherent RFRS groups_], arXiv:2603.16763v1, Corollary 4.9 gives route A.]
#bib[DT][Morris W. Hirsch, #link(hirsch+"#page=195")[_Differential Topology_], ch. 8, Theorems 1.3 and 3.1. Jiayong Li and Jordan Alan Watts, #link(smale+"#page=2")[_The orientation-preserving diffeomorphism group of $S^2$ deforms to $SO(3)$ smoothly_], Transformation Groups *16* (2011), 537-553. Theorem 1.5 in arXiv:0912.2877.]

#subhead[The appendix and the original question]
#bib[JZ][Andrei Jaikin-Zapirain, #link(jz)[_The universality of Hughes-free division rings_], Selecta Math. *27* (2021), article 74. Corollary 1.3 supplies the rank comparison.]
#bib[OS][Boris Okun and Kevin Schreve, #link("https://ems.press/journals/ggd/articles/14298615")[_Orders and fibering_], Groups Geom. Dyn., DOI #box[10.4171/GGD/870]. See #link(os+"#page=14")[arXiv:2403.16102v3, pp. 13-14], especially the claim in the proof of #box[Theorem 7.1].]
#bib[Q][R. İnanç Baykur, Robion C. Kirby and Daniel Ruberman (eds.), #link(k3+"#page=222")[_K3_, Problem 4.40], AMS, 2026. Maggie Miller and Ryan Stees, #link(ms+"#page=1")[_Non-concordant 2-links in simply-connected 4-manifolds_], arXiv:2610.38979, Question 1.3. Their examples have ambient manifold $S^2 times S^2$.]

#subhead[What the Lean project proves]
#small[
  *Group theory.* #raw("TwoLink.Algebra.theorem_1_1") derives both assertions of TI from explicit forms of JZ and OS. It proves $H_2(P;ZZ)=0$, $cd_ZZ P <= 2$ and, for nontrivial $P$, the normal cover of prime-power index for each prescribed prime.

  *Slicing.* #raw("TwoLink.every_two_link_is_slice") uses JZ, OS, #raw("ComplementFacts") and #raw("CochranCriterion"). Lean constructs the quotient and the two finite covers, proves finite presentation and checks the homology required by Cochran. The proof draws on TI, §§3-4, without taking TI, FS or FH as hypotheses.

  *Concordance.* #raw("TwoLink.any_two_links_are_concordant") also assumes #raw("PunctureAndGlue") for the prescribed endpoints. These five inputs remain explicit. Lean checks the deduction from them.

  *Short proofs.* The original routes A and B remain available as #raw("no_nonconcordant_pair_of_coherence") and #raw("no_nonconcordant_pair_of_fibering"). The appendix and the Lean proof differ in some intermediate arguments.
]
