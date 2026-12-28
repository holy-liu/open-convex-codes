#let docName="Open convex neural codes are undecidable from dimension three on"
#let runTitle="Open convex neural codes"
#let accent = rgb("#00665E")
#let ink = rgb("#142C3C")
#let light = rgb("#E7F3F0")
#let gold = rgb("#A64A23")
#let gray = rgb("#46606A")
#let sans = ("Segoe UI", "Arial")
#let serif = ("Libertinus Serif", "Cambria")
#let meta(body, size:8.3pt, color:gray) = text(body, font:sans, size:size, fill:color)
#let lbl(body) = text(body,font:sans, weight:"bold",size:8.0pt,fill:accent,tracking:0.65pt)
#let hd(txt) = text(font:sans,size:13pt,weight:650,fill:ink,txt)
#let note(body) = block(inset:(left:10pt, right:10pt, top:8pt, bottom:8pt),fill:light,stroke:(left:2.2pt+accent),width:100%,body)
#let caption(body) = block(width:100%,above:5pt,below:8pt)[#set par(justify:false,leading:3pt)
  #meta(body,size:9pt)]
#let theorem(num, name, body) = block(width:100%,above:8pt,below:8pt)[#text(fill:accent,weight:"bold")[#num.] *#name.* #body]
#let sub(name) = block(above:12pt,below:7pt,sticky:true)[#hd(name)]
#let section(n,name) = block(width:100%,above:0pt,below:12pt,sticky:true)[#set par(justify:false)
  #text(font:sans,weight:"bold",size:17.8pt,fill:ink)[#text(fill:accent)[#n]#h(.55em)#name]]
#let done = box(width:6pt,height:6pt,stroke:0.7pt+accent)
#let new(n,name) = {pagebreak(); section(n,name)}
#let words(body)=text(font:sans,fill:accent,size:9pt,weight:600,body)
#let ref(url,t) = link(url,text(t,fill:accent))
#set document(title:docName,author:"AI-assisted research draft")
#set page(paper:"a4", margin:(left:23mm,right:23mm,top:23mm,bottom:24mm),
 header: context [
    #if counter(page).get().first()>1 [
      #grid(columns:(1fr,auto),align:(left+horizon,right+horizon),
        lbl[COMBINATORICS  /  CONVEX GEOMETRY],meta(runTitle))
      #v(-1pt)
      #line(length:100%,stroke:0.45pt+rgb("#BBCCCE"))
    ]
  ],footer: context [
    #line(length:100%,stroke:0.45pt+rgb("#BBCCCE"))
    #v(-1pt)
    #grid(columns:(1fr,auto),align:(left+horizon,right+horizon),
    meta[Research draft  ·  28 December 2026  ·  For independent verification],
    text(font:sans,fill:accent,weight:600,size:9pt)[#counter(page).display("1") / #counter(page).final().first()])
  ])
#set text(size:11.65pt,font:serif,lang:"en",fill:ink,ligatures:true)
#set par(justify:true,leading:.62em,spacing:.92em,first-line-indent:0pt)
#set list(indent:0pt,body-indent:11pt,spacing:5pt,marker:text(fill:accent)[•])
#set enum(indent:0pt,body-indent:6pt,spacing:5pt)
#show math.equation: set text(font:"New Computer Modern Math")
#show math.equation.where(block:true): set block(above:7.5pt,below:7.5pt)
#let title(tag,name,subtitle)=block(width:100%,below:13pt)[
#set par(justify:false,leading:0.58em)
#line(length:32mm,stroke:2pt+accent)
#v(4pt)
#lbl(tag)
#v(1pt)
#text(font:serif,size:26pt,weight:"bold",fill:ink)[#name]
#v(3pt)
#meta(subtitle,size:10pt)
]

#title([DISCRETE GEOMETRY  /  COMPUTABILITY],
[Open convex neural codes are\ undecidable from dimension three on],
[Realizability, the arithmetical hierarchy and the computation of models])

#sub[Abstract]

We construct a finite family of constraints on exact membership patterns of open convex sets. In any realization they force points with homogeneous coordinates quadratic in an integer index. Two dilations of the index implement the shifts of a quadrant tiling. An additional open set detects a tail of the sequence. We determine the arithmetical complexity by a quantitative cover estimate and encode path problems for computable trees. One code admits no computably enumerable open realization in any finite dimension.

#sub[The decision problem]

A code $C subset.eq 2^L$ on finitely many labels contains the empty word. An open convex realization consists of open convex sets $U_i subset.eq RR^d$ whose exact words are
$ C = { {i in L : p in U_i} : p in RR^d }. $
The input lists the labels and the codewords. Write $cal(O)_d$ for the class of such inputs admitting a realization in dimension $d$, and $cal(O)_star$ for their union over finite dimensions.

#note[
*Theorem 1.* For each fixed $d gt.eq 3$ neither $cal(O)_d$ nor its complement is computably enumerable. The same holds for $cal(O)_star$. In particular all these recognition problems are undecidable, also when bounded regions are required.
]

#theorem[Theorem 2][A geometric consequence][Some code in $cal(O)_3$ has no open convex realization in any dimension by sets definable, with parameters, in an o-minimal expansion of the real field. In every realization one specified label changes membership infinitely often along a rational curve of degree at most two.]

Intersecting every region with a large open ball retains all the words if the ball contains one witness per word. Only the empty word can occur outside it. Products with open intervals preserve the code in higher dimensions.

Theorem 1 answers Question 4.5 of Chen, Frick and Shiu [1] and the question discussed by Kunin, Lienkaemper and Rosen [2]. The plane is decidable by Bukh and Jeffs [3]. On a line one can order interval endpoints. Our construction uses the sign geometry of D’Ambrosio [4]. This paper concerns open convex sets throughout.

#sub[Stronger results]
Theorem 6 places recognition at $Sigma^0_2$ and proves many-one completeness in unrestricted dimension and in each fixed dimension at least four. In dimension three we prove completeness by finite disjunctions. Theorems 10–12 describe the computational power needed to present realizations. With an effectiveness requirement, recognition rises to $Sigma^0_3$ even on inputs promised realizable in dimension four.


#new[1][From word lists to tilings]

#sub[Finite conditions]
A specification consists of Boolean implications required of each word separately and Boolean patterns each required of at least one word. Every condition is decidable on a finite code. One label $D$ represents a domain and every other label implies $D$. All further implications are internal to $D$. A negated label means absence.

Given $N$ labels, enumerate all families of subsets of $[N]$ containing $emptyset$ and satisfying the conditions. A specification is realizable exactly if at least one of these finitely many exact codes is realizable. This finite disjunction preserves both computable enumerability and co-computable enumerability. In the first case dovetail the recognizers until one succeeds. In the second, to recognize failure wait until every candidate has been certified unrealizable, immediately succeeding on an empty list.

#sub[The input on a quadrant]
Fix a finite alphabet $S$, allowed origin set $I subset.eq S$, two relations $R_2, R_3 subset.eq S times S$ and a set $J subset.eq S$. Seek $c: NN^2 arrow.r S$, with indices starting at zero, such that

#show math.equation.where(block:true): set math.equation(numbering:"(1)")
$ c(0,0) in I, quad &|c^(-1)(J)| < infinity, \
(c(i,j),c(i+1,j)) &in R_2, \
(c(i,j),c(i,j+1)) &in R_3. $ <tiling>
#show math.equation.where(block:true): set math.equation(numbering:none)

Include a spare symbol $bot in.not I union J$ allowed next to itself in both directions and incompatible with all other symbols. It cannot occur in a seeded tiling.

#note[
*Proposition 3.* There is an effective finite specification such that a tiling satisfying (1) gives a bounded open convex realization in $RR^3$, while an open convex realization in any finite dimension gives such a tiling.
]

#let node(x,y,k,on:false)=place(top+left,dx:x,dy:y,box(width:23pt,height:15pt,radius:2pt,stroke:0.6pt+accent,fill:if on {accent}else{white},align(center+horizon,text(font:sans,size:9.4pt,weight:"bold",fill:if on{white}else{ink},str(k)))))
#block(width:100%,height:117pt,above:12pt,below:6pt)[
#for j in range(3){
  for i in range(4) {
    let x=9pt+51pt*i
    let y=92pt - 39pt*j
    if i < 3 {place(top+left,dx:x+26pt,dy:y+1pt,text(fill:accent,size:12pt)[$-->$])}
    if j < 2 {place(top+left,dx:x+8pt,dy:y - 20pt,text(fill:gold,size:12pt)[$arrow.t$])}
    node(x,y,calc.pow(2,i)*calc.pow(3,j),on:(i==0 and j==0 or i==1 and j==1))
  }
}
#place(top+left,dx:218pt,dy:10pt,box(width:221pt)[
  #set par(justify:false,leading:.44em)
  #lbl[ONE INTEGER PER SITE]\
  $ n(i,j)=2^i 3^j. $
  #meta(size:10.2pt)[Multiplication by 2 moves right. Multiplication by 3 moves up. At site $(1,1)$ the two paths have to reach the same point, even in an ambient space of unknown dimension.]
])
]
The separate operation $n mapsto n+1$ will generate all integer witnesses, independently of the dilations. This allows a neighborhood of uniform absolute width at each integer even though grid positions are multiplicatively indexed. At integers with other prime factors the spare symbol fills the unused sites without transmitting any information to the grid.


#new[2][Calibrating rational coordinates]
Use homogeneous coordinates $P=(x,y,w,z)$ in $RR^4$. Assign pairs of disjoint labels $h^+, h^-$ to nonzero rational linear forms, with proportional forms sharing a pair and signs adjusted for orientation. Write $[h=0]$ for absence of both labels. In the source model take the exact positive and negative sides of $h$ inside a bounded open domain $D$ in an affine chart $g(P)=1$.

In any other realization choose an affine separator for each pair. The two open sets lie on its strict sides. Vanishing of the separator implies $[h=0]$. We will never infer vanishing just from the two absences.

#theorem[Lemma 4][Calibration, after D’Ambrosio][For any finite list of such forms we can add finitely many sign pairs and conditions with two properties. The exact sign model satisfies them in a large chart ball, with rational $g$ in any prescribed nonempty open region given by strict rational linear inequalities. In every open convex realization there is a surjective linear map $F:RR^(d+1) arrow.r RR^4$ making the original separators positive multiples of $h(F(p,1))$.]

*Proof.* To impose a line incidence among three distinct projective rows, extend them to six rational rows on their projective line. Their quotient has dimension two. Allow in $D$ just its twelve chamber patterns, twelve rays and all-zero pattern, and require every chamber. Appendix A proves that the corresponding separators have rank two. Each pair has rank two since all four strict sign combinations occur. The coefficients of a dependence on three rows have determined signs up to simultaneous reversal. Precisely these signs and their negatives are missing among strict triples.

Start with the four coordinate rows, the six pair sums and the sum of the four coordinates. Impose each defining pair incidence and express the total via each of the three partitions into two pairs. Require fifteen of the sixteen strict orthants of the coordinate rows. Their separators must be independent, since a nonzero relation excludes at least two opposite orthants. Rescale them so that the total separator is their sum. The dependence signs allow positive rescaling. Uniqueness of coefficients for the three partitions forces the six pair sums up to positive multiples.

Intersections of two distinct lines through earlier rows now force new rational projective points, even in a larger projective space. To see this constructively, take one coordinate point as origin in a dual affine chart. The other three give directions at infinity and the sums with the origin give unit points. In a coordinate plane the two diagonals are available from a pair sum and the line through the two unit points. Lift $(a,0)$ to $(a,1)$ vertically and project back along a diagonal to obtain $a plus.minus 1$. Parallels give integer pairs. The line to $(m,n)$ meets height one at $(m/n,1)$ for $n eq.not 0$, giving rational axis points. To add a third coordinate to a nonzero planar point, intersect its vertical with the parallel to its radial line through the third axis point. Changing charts covers all rational points. Reuse any already constructed point.

 Choose $g$ with all four coefficients nonzero, outside the finitely many pencil spans. Rational search works since the excluded proper subspaces have empty interior. Every pencil axis meets the chart, so all chambers occur. Only the orthant with all four terms of $g(P)$ negative is lost. Require the other fifteen. One large ball contains the needed witnesses. The four rescaled coordinate separators define $F$. #done


#new[3][Four common lifts]
For an open convex region $A subset.eq RR^d$ use its homogenization
$ hat(A) = {lambda(p,1):lambda>0, p in A}. $
It is an open convex cone. The sum of the cone and its closure lies in the cone. Approximate the second summand from inside, absorb the discrepancy into the first by openness, and add. Tests at a vector with positive last coordinate mean tests after normalization. Zero equations are homogeneous.

Write $u=(x,y,w)$. Let $e_x,e_y,e_w,e_z$ be coordinate vectors. Use the four centers
$ a_0=e_z, quad a_i=e_i-e_z quad (i=x,y,w), quad b=(2,100,1,0). $
Require $g_x,g_y,g_w > g_z > 0$, so that each center and $b$ lies on a positive chart ray. For each state name $A$ provide four labels. In the source take an open convex cone $S_A$ in the $u$-coordinates containing $(2,100,1)$ and use the tests
$ A^0 : u in S_A, quad A^i : u+z e_i in S_A quad (i=x,y,w). $ 

#note[
*Lemma 5.* For each $nu in {0,x,y,w}$ we can enforce by finite word conditions a single vector
$ Y_nu in hat(D) inter limits(inter.big)_A overline(hat(A^nu)), quad F Y_nu=a_nu, $
valid simultaneously for all states in any realization. These conditions hold in the source.
]

*Proof.* Complete $a_nu,b$ to a rational basis with coordinate forms $(t,s,r,q)$, respectively. Include the signs of $t,q,r,s$ in Lemma 4. Use the pencil
$ r, quad s, quad s-r, quad s-2r, quad s-3r, quad s-4r. $
Impose its sign restrictions. For each strict chamber require two witnesses with $t^+$, one with $q^+$ and the other with $q^-$. They exist near the chart point of $a_nu$. For every $A$ impose
$ t^+ and [q=0] and [r=0] and s^+ quad ==> quad A^nu. $
In the source the relevant linear test map kills $a_nu$ and sends $b$ to $(2,100,1)$, proving the implication.

In an arbitrary realization take the slice of $D inter t^+$ by the actual equation $q(F(p,1))=0$. Joining the two witnesses preserves all their chamber signs and crosses this slice. Apply Appendix A inside the relatively open convex slice. A segment on the $r$ separator with $s^+$ present approaches the common crossing. The same segment lies in every $A^nu$ by the implication. Its endpoint belongs to $D$ and maps to a positive multiple of $a_nu$ since $r=s=q=0$ and $t>0$. Rescale its homogenization. #done

#block(width:100%,height:111pt,above:18pt)[
  #place(top+left,dx:0pt,dy:83pt,line(end:(156pt,0pt),stroke:0.6pt+gray))
  #place(top+left,dx:15pt,dy:13pt,line(end:(0pt,85pt),stroke:0.6pt+gray))
  #place(top+left,dx:15pt,dy:83pt,polygon(fill:light,stroke:none,(0pt,0pt),(120pt,-19pt),(120pt,-71pt)))
  #place(top+left,dx:15pt,dy:83pt,line(end:(120pt,-45pt),stroke:1.6pt+accent))
  #place(top+left,dx:11.5pt,dy:79.5pt,circle(radius:3.5pt,fill:white,stroke:1pt+gold))
  #place(top+left,dx:106pt,dy:44pt,circle(radius:3pt,fill:accent))
  #place(top+left,dx:131pt,dy:26pt,meta[$a_nu+epsilon b$])
  #place(top+left,dx:23pt,dy:85pt,meta[$a_nu$])
  #place(top+left,dx:194pt,dy:11pt,box(width:255pt)[
    #set par(justify:false,leading:.45em)
    #lbl[SHARED APPROACH]\
    #meta(size:10pt)[In the source, positive combinations of $a_nu$ and $b$ normalize to a common approach ray. In an arbitrary model the pencil supplies one approach to one endpoint for every state of the chosen index.]
  ])
]


#new[4][The finite list of operations]

#sub[Adding a linear increment]
Choose $i in {x,y,w}$ and a rational linear form $ell$ on $u$. To send state $A$ into $B$ under $u mapsto u+ell(u)e_i$, impose
$ A^0 and [z-ell(u)=0] ==> B^i, quad B^i and [z=0] ==> B^0. $
These hold in the source if the map sends $S_A$ into $S_B$. Include all needed forms in Lemma~4.

Suppose $X in hat(A^0)$ and $F X=(u,0)$, with $ell(u) gt.eq 0$. Adding $ell(u)Y_0$ keeps the point in that open cone and makes the first equation true, giving membership in $hat(B^i)$. Now add $ell(u)Y_i$. It keeps that membership and restores $z=0$. Thus
$ X + ell(u)V_i in hat(B^0), quad V_i = Y_0+Y_i in hat(D), quad F V_i=e_i. $
Fix these vectors once for the whole construction. After any legal sequence carrying $u$ to $u'$ the actual endpoint, including every coordinate in the kernel of $F$, is
$ X + sum_(i=x,y,w) (u'_i-u_i)V_i. $

#sub[States and rules]
Use states $G,E$, a color state $C_a$ for every $a in S$ and states $P_(k,a)$ for $k=2,3$. Each row uses a fresh intermediate state after its first update. Use both values of $k$ in the last two rows.
#align(center)[
  #set text(size:11.2pt)
  #table(columns:(.86fr,1.6fr,1.6fr,1fr),align:center+horizon,inset:6pt,stroke:none,
  fill:(x,y)=>if y==0 {ink}else if calc.odd(y){light}else{rgb("#f5f8f7")},
  ..("Source","First update","Second update","Destination").map(x=>meta(x,color:white,size:9pt)),
  [$G$],[$y arrow.l y+2x+w$],[$x arrow.l x+w$],[$G$],
  [$C_a$],[$y arrow.l k^2 y$],[$x arrow.l k x$],[$P_(k,a)$],
  [$E$],[$x arrow.l k x$],[$w arrow.l k^2 w$],[$E$])
]
#v(3pt)
+ *Seed.* Require all eight strict signs of $(x-w,y-w,z)$ with both $w^+$ and $G^0$ present.
+ *Exclusion.* Require $E^0 ==> (y+w-2x)^+$.
+ *Tiles.* At $[z=0]$ with $G^0$ present and $E^0$ absent, require exactly one $C_a^0$. At such a word require $a in I$ if $[x-w=0]$ and $[y-w=0]$. For each $P_(k,b)^0$ present require $(b,a) in R_k$.
+ *Finite exceptions.* For a separate open convex label $H$ impose $[x=0] and [w=0] and [z=0] ==> H$ within $D$. At the tile tests require $a in.not J$ whenever $H$ is present.

#sub[Why a second coordinate is used for the update]
The auxiliary coordinate $z$ first stores the desired increment and is then returned to zero. The two additions can both be positive in the chart even though their changes to $z$ cancel. In particular the construction needs only the positive center rays. The last row of the table realizes inverse scaling after normalization by $w$, without subtracting a positive multiple of any chosen lift.


#new[5][Extracting a tiling in any dimension]

#sub[An exact starting point]
There is $X_1 in hat(G^0)$ with $F X_1=(1,1,1,0)$. Take one witness for each strict sign choice from the seed test. The convex hull of their actual triples $(x-w,y-w,z)$ contains zero. Otherwise strict separation gives a nonzero linear functional positive on all eight triples, impossible for the opposite orthant. The corresponding convex combination retains $G^0$ and $w^+$ and can be rescaled to $w=1$.

#note[
For all positive integers $n$ set
$ X_n = X_1+(n-1)V_x+(n^2-1)V_y, quad F X_n=(n,n^2,1,0). $
Translation gives each $X_n$ the label $G^0$. Dilation sends $X_n$ with $C_a^0$ to the very point $X_(k n)$ with $P_(k,a)^0$.
]
Indeed translation changes $y$ by $2n+1$ and $x$ by one, which proves the first assertion inductively. For dilation the increments are $(k^2-1)n^2$ and $(k-1)n$. Every increment is positive. The common displacement formula of §4 proves both assertions before applying $F$.

#sub[Excluding the exceptional state]
We claim $E^0$ is absent at every $X_n$ with $n=2^i 3^j$. An $E^0$ vector over $lambda(n,n^2,1,0)$ for $lambda>0$ would give, whenever $k$ divides $n$ and $k in {2,3}$, another such vector over
$ lambda (k n,n^2,k^2,0) = lambda k^2 (n/k,(n/k)^2,1,0). $
Repeat until the index reaches one. The strict sign demanded for $y+w-2x$ is impossible there. Only existence over the indicated coordinates is needed in this argument.

#sub[Reading the symbols]
Use the unique color at $X_(2^i 3^j)$ as $c(i,j)$. The extra tests at the seed force $c(0,0) in I$. The two forward operations prove the adjacency constraints from the labels $P_(k,a)^0$ carried to the destination. The two paths around a square have exactly the same endpoint.

Finally $X_n/n^2 arrow.r V_y$. This limit belongs to $hat(D)$ and maps to $(0,1,0,0)$. Since $x=w=z=0$, the rule for $H$ puts the limit in $hat(H)$. Openness gives $H$ at every sufficiently large $X_n$. Distinct pairs $(i,j)$ have distinct indices by unique factorization, so only finitely many sites can carry colors in $J$. This proves the extraction half of Proposition 3. #done

#sub[A check at the first square]
#align(center)[
  #set text(size:10.9pt)
  #table(columns:(1.1fr,1.2fr,1.3fr,1.5fr),align:center+horizon,inset:5pt,stroke:none,
  fill:(x,y)=>if y==0 {ink}else if calc.odd(y){light}else{rgb("#f5f8f7")},
  ..("Indices","First change","Second change","Total change").map(x=>meta(x,color:white,size:9pt)),
  [$1->2->6$],[$V_x+3 V_y$],[$4V_x+32V_y$],[$5V_x+35V_y$],
  [$1->3->6$],[$2V_x+8 V_y$],[$3V_x+27V_y$],[$5V_x+35V_y$])
]
#caption[The actual vectors coincide. Thus the same tile at index 6 must satisfy the rules coming from indices 2 and 3.]


#new[6][Convex interpolation on the parabola]

Suppose $c$ satisfies (1). For $n gt.eq 1$ let $a_n=c(i,j)$ if $n=2^i 3^j$, and $a_n=bot$ otherwise. Then $(a_n,a_(k n)) in R_k$ for $k=2,3$, and only finitely many $a_n$ belong to $J$.

Use $w>0$ and let $(t,v)=(x/w,y/w)$. Interpolate the values $n^2$ at successive nonnegative integers by straight lines, obtaining a convex function $f$. For $n lt.eq t lt.eq n+1$ we have
$ f(t)=t^2+(t-n)(n+1-t), quad f(t+1)= f(t)+2t+1. $
Define the cones by positive homogenization of the following normalized regions.
$ S_G &: quad t > 1/2, quad v>f(t)-1/100, \
   S_E &: quad t>0, quad v> t^2, \
   S_(C_a) &: quad (t,v) in S_G, quad v>2n t-n^2+1/10 quad "for all " n gt.eq 1 " with " a_n eq.not a. $
These are open and convex. In the last intersection the right-hand sides tend to negative infinity uniformly for bounded $t$, so only finitely many inequalities matter locally. The seed $(1,1)$ belongs to $S_G$.

#block(width:100%,height:134pt,above:14pt,below:3pt)[
  #let pts(f) = range(201).map(i=> (i*1.58pt,(104 - 310*f(i/100))*1pt))
  #let quadratic(t) = (t - calc.floor(t))*(1 - t + calc.floor(t))
  #let bound(t) = quadratic(t) - 0.01
  #let linecut(t) = 0.1 - calc.pow(t - 1,2)
  #place(top+left,dx:14pt,dy:3pt,polygon(fill:light,stroke:none,..pts(bound),(316pt,0pt),(0pt,0pt)))
  #place(top+left,dx:14pt,dy:3pt,polygon(fill:none,stroke:1pt+accent,..pts(bound),(316pt,107.1pt)))
  #place(top+left,dx:14pt,dy:107.1pt,line(end:(316pt,0pt),stroke:3pt+white))
  #place(top+left,dx:14pt,dy:107pt,line(end:(316pt,0pt),stroke:0.8pt+ink))
  #place(top+left,dx:14pt,dy:3pt,polygon(fill:none,stroke:1pt+gold,..pts(linecut).slice(67,134)))
  #place(top+left,dx:117pt,dy:110pt,line(end:(110pt,0pt),stroke:1.7pt+white))
  #for i in range(3){
    place(top+left,dx:11pt+158pt*i,dy:104pt,circle(radius:3pt,fill:ink))
    place(top+left,dx:11pt+158pt*i,dy:114pt,meta(size:9pt,str(i+1)))
  }
  #place(top+left,dx:354pt,dy:4pt,box(width:109pt)[
   #set par(justify:false,leading:.32em)
   #lbl[HEIGHT]\
   $v-t^2$ \
   #meta(size:9pt,color:accent)[Carrier boundary] \
   #meta(size:9pt,color:gold)[Raised tangent at $n=2$] \
   #meta(size:9pt)[The horizontal line is the parabola in these coordinates.]
  ])
]
#caption[Subtracting $t^2$ makes the small regions at integer sites visible. The shaded region is the carrier. Only its part at or below the horizontal line needs a unique color.]

#sub[Exactly one color]
At a point of $S_G without S_E$, we have $t^2-1/100 < v lt.eq t^2$. The distances to successive integers have product less than $1/100$, with at least one distance at least $1/2$. Hence $|t-n|<1/50$ for a unique positive integer $n$. The cut indexed by $n$ fails, since
$ 2n t-n^2+1/10=t^2-(t-n)^2+1/10>t^2. $
Every other cut holds, since $|t-m|>49/50$ for $m eq.not n$. Thus precisely the color $C_(a_n)$ occurs.


#new[7][Verifying the three-dimensional model]

#sub[The intermediate states]
Use the image of the source cone under the first update as each intermediate cone. For $P_(k,a)$ use the image of $S_(C_a)$ after both updates. These maps are invertible and linear before normalization. The identity for $f(t+1)$ sends $S_G$ into itself under the first row of the table. The last row preserves $S_E$ by $(t,v) mapsto (t/k,v/k^2)$.

All the states contain the common vector $(2,100,1)$. The table gives the normalized preimages to check. For the color cones, $t>1/2$ and $v$ is strictly above both the interpolant and every raised tangent. Indeed $t lt.eq 2$ in these checks, while $v gt.eq 100/9$.
#align(center)[
#set text(size:11pt)
#table(columns:(2fr,1.2fr,1fr),align:(left+horizon,center+horizon,center+horizon),stroke:none,inset:6pt,
 fill:(x,y)=>if y==0 {ink}else if calc.odd(y){light}else{rgb("#f5f8f7")},
 ..("Target","Preimage","Source").map(x=>meta(x,color:white,size:9pt)),
 [First translation step],[$(2,95)$],[$G$],
 [First color step],[$(2,100/k^2)$],[$C_a$],
 [Full color step],[$(2/k,100/k^2)$],[$C_a$],
 [First inverse step],[$(2/k,100)$],[$E$])
]
#sub[No unintended edges]
At a tile test near integer $n$, suppose $P_(k,b)$ holds. Its preimage $(t/k,v/k^2)$ lies in $S_(C_b)$ and is outside $S_E$ because $v lt.eq t^2$. Thus $|t/k-m|<1/50$ for an integer $m gt.eq 1$ with $a_m=b$. It follows that
$ |n-k m| lt.eq |n-t| + k |t/k-m| < (1+k)/50 < 1. $
Hence $n=k m$ and the edge is legal. The check holds also on the parabola itself.

#sub[The limit condition and the chart]
Choose a positive integer $T$ exceeding $(n+1)^2$ at the finitely many sites with $a_n in J$, and use $H=D inter {y>T w}$. On $x=w=z=0$ the chart forces $y>0$. At a tile test carrying a symbol in $J$ we have $v lt.eq t^2 < (n+1)^2 < T$.

In the chart of §3 use the stated labels inside a sufficiently large open ball. The center witnesses occur arbitrarily near the centers. The eight strict seed patterns occur near the seed since the three independent rows $x-w,y-w,z$ vanish on its ray and $g$ does not. The exclusion follows from $v>t^2 gt.eq 2t-1$. All label sets are open and convex in this affine three-space. No label occurs outside the ball. Proposition 3 follows. #done


#new[8][Both directions of non-enumerability]

We give the seeded computation argument to distinguish the two uses of Proposition 3. Take a deterministic Turing machine on a one-sided tape with a left end, started on a blank tape. Its halting problem is undecidable. A finite input can be written by an initialization routine and a two-sided tape folded into two tracks. The halting set is computably enumerable by simulation, so its complement is not.

#sub[Writing a computation on the quadrant]
A cell letter is either an ordinary tape symbol or one marked with the machine state at the position of the head. On a legal configuration the new letter at a position depends only on its current letter and its two neighbors. Put a sentinel $hash$ just to the left of the first position. Write the radius-one update as $phi(l,b,r)$, completing it arbitrarily on unused triples.

A tile stores $(l,b,r)$ and an initial-row bit. The sentinel is disallowed as a center or right entry. The relations require the following tests.

- Adjacent horizontal triples overlap in both shared entries and have the same bit.
- The next vertical center equals $phi(l,b,r)$. The sentinel status of the left entry is preserved, and the next bit is zero.
- At the origin require the sentinel, the initial head on a blank cell and bit one. At other bit-one tiles, identified by nonsentinel left entries, require a blank center.

Include the isolated spare symbol. The first row must encode the initial tape, with just one head. Every next row is then forced, and conversely a computation fills the quadrant. Horizontal compatibility prevents the left sentinel anywhere except the first column.

#sub[Two choices of forbidden behavior]
#note[
*Nonhalting.* Exclude tiles with a halting head at their center. Take $J=emptyset$. A valid tiling exists exactly when the machine never halts.
]
#note[
*Halting.* Allow halting heads and keep a halted configuration unchanged thereafter. Take $J$ to be the tiles with a nonhalting head at their center. A nonhalting computation gives one such tile in every row. A halting run gives finitely many in total.
]
If the positive codes were computably enumerable, the first choice and the finite list of §1 would recognize nonhalting. If the negative codes were computably enumerable, the second choice would recognize nonhalting by waiting for every candidate to fail. Both are impossible. Positive instances work in three dimensions and negative ones in none. This proves Theorem 1. #done


#new[9][A label with infinitely many alternations]
Use symbols $0,1,bot$. Require zero at the origin, opposite bits horizontally and equal bits vertically. Keep the isolated spare and set $J=emptyset$. A valid tiling is $c(i,j)= i mod 2$. Take the exact code of the model in §§6–7 for this tiling. Every realization of that code satisfies the conditions used for extraction.

For real $t gt.eq 1$ put
$ X(t)=X_1+(t-1)V_x+(t^2-1)V_y, quad
  p(t) = (X(t)_(1:d))/(X(t)_(d+1)). $
The denominator is positive since all three vectors in the sum have positive last coordinate. The label $C_0^0$ alternates in membership at the points $p(2^i)$. If that label were definable in an o-minimal expansion of the ordered real field, its inverse image under the rational map $p$ would be a finite union of intervals and points. Such a subset of the real line has eventually constant membership. This contradiction proves Theorem 2. #done

#sub[Specializing to polynomial descriptions]
For a semialgebraic label the obstruction can be seen without model theory. Substitute the parametrization into each polynomial sign in its description. Clearing the positive denominator leaves a univariate polynomial. Each such sign is eventually constant, including the case of the zero polynomial. Any finite Boolean combination is therefore eventually constant.

#sub[An exact instance]
The accompanying generator gives sign labels and rules for this example. It uses the chart $2x+4y+8w+z=1$ and intersects it with an open cube of radius 2903 in the maximum norm. The membership predicates in §§6–7 and the finite list of calibrated signs specify a code by taking the word at *every real point*. The program also evaluates those predicates at rational points using integer and rational arithmetic.

#align(center)[
 #set text(size:11pt)
 #table(columns:(1.7fr,.7fr,1.7fr,.7fr),stroke:none,inset:6pt,
 fill:(x,y)=>if calc.even(y){light}else{rgb("#f5f8f7")},
 [Labels],[*822*],[Sign pairs],[*370*],
 [Six-line pencils],[*170*],[Projective intersections],[*83*],
 [Boolean clauses],[*1,326*],[Witness requirements],[*2,159*])
]
#caption[These counts describe a finite specification. The witness words alone need not realize the entire code. The argument uses no finite sampling assertion about all points of the chart.]


#new[10][The complexity of recognition]
Write $Sigma^0_2$ for the class of predicates $exists a forall b thin R(e,a,b)$ with $R$ computable. A many-one reduction computes one input and returns its answer. A disjunctive truth-table reduction computes a finite list and returns the disjunction of the answers.

#note[
*Theorem 6.* The classes $cal(O)_star$ and $cal(O)_d$ for fixed $d gt.eq 4$ are $Sigma^0_2$-complete under computable many-one reductions. The class $cal(O)_3$ is in $Sigma^0_2$ and is complete for that class under disjunctive truth-table reductions.
]

#sub[Measuring the depth of a point]
Fix $d gt.eq 1$. Bound and rescale a realization into the interior of $Q=[-1,1]^d$. For a nonempty region use its concave margin
$ f_i(x)= min_(norm(u)_2 = 1) (sup_(p in U_i) u dot p-u dot x). $
The support function is continuous by boundedness. The minimum is positive exactly on $U_i$ by separation, and $B(x,f_i(x)) subset.eq U_i$ whenever $f_i(x)>0$. It is $1$-Lipschitz as an infimum of functions with that bound. For an empty region put $f_i=-1$. On $Q$ we have $-2d lt.eq f_i(x) lt.eq 1-norm(x)_infinity$.

Choose a witness of each word. Take $r=1/N$ with $N gt.eq 1$ so that every label present at each witness has margin at least $r$. Thus every simultaneously active family has a common witness this deep.

#theorem[Lemma 7][A cover estimate][Suppose $0<rho lt.eq 1$, $B(x,rho) subset.eq Q$ and the labels in $J$ cover this open ball. Then $max_(j in J) f_j(x) gt.eq r rho/(8d)$.]

Discard empty regions. Write $eta=r rho/(8d)$ and suppose $f_j(x)<eta$ throughout $J$. Choose inward unit normals $n_j$ at minimizing supports, so
$ f_j(y) lt.eq f_j(x)+n_j dot (y-x). $
On the closed ball of radius $rho/2$ about $x$, normalize $max(0,f_j(y))$ by their positive sum to get continuous weights $lambda_j(y)$. Put $V(y)=sum_j lambda_j(y)n_j$. For the positive weights at $y$ choose a common deep witness $p$. Then
$ V(y) dot (p-x) gt.eq r-eta, quad norm(V(y))_2 gt.eq (r-eta)/(2d)> r/(4d), $
since $norm(p-x)_2 lt.eq 2 sqrt(d) lt.eq 2d$. Brouwer’s theorem gives a fixed point of the continuous self-map $y mapsto x-(rho/2)V(y)/norm(V(y))_2$ of the closed ball. There
$ V(y) dot (y-x)=-(rho/2)norm(V(y))_2 < -eta. $
But every positive weight gives $n_j dot (y-x)>-eta$ by its supporting inequality. Averaging is a contradiction. #done


#new[11][Testing a code at finite resolutions]

For a forbidden nonempty word $sigma in.not C$, the intersection of its regions is covered by the remaining regions. Take $a_+=max(a,0)$ and an empty maximum of nonnegative numbers to be zero. Applying Lemma 7 with the smallest positive active margin as radius gives a closed inequality, valid everywhere on $Q$.
#note[
$ max_(j in.not sigma) (f_j(x))_+ gt.eq 1/(8d N) min_(i in sigma) (f_i(x))_+ . quad (10) $
]
With no remaining region the right side must be zero since otherwise all labels occur. If some label of $sigma$ is absent the inequality holds automatically.

#sub[What to decide]
Fix $d,N$. At stage $m gt.eq 1$ take the nested grid $Q_m=Q inter (2^(-m)ZZ)^d$. The unknowns are real values of the functions $f_i$ on this finite grid. Impose three families of constraints.

+ Require $-2d lt.eq f_i(x) lt.eq 1-norm(x)_infinity$, the bounds $|f_i(x)-f_i(y)| lt.eq norm(x-y)_1$, and midpoint concavity whenever the midpoint and both endpoints are present.
+ Require (10) for every forbidden nonempty word at every grid point.
+ For each prescribed nonempty word $w$ and every $1 lt.eq k lt.eq m$, require some $q in Q_k$ with $f_i(q) gt.eq 1/N-d 2^(-k)$ for labels in $w$, and $f_i(q) lt.eq d 2^(-k)$ for the remaining labels.

All constraints are Boolean combinations of weak rational linear comparisons. Enumerate the finite alternatives and eliminate variables in each linear system. Thus feasibility is decidable. An actual realization passes every stage for some $N$, by rounding its witnesses to the grids.

#sub[Why the tests suffice]
Suppose every stage for one $N$ is feasible. Take a diagonal subsequence of solutions over increasing stages. Boundedness and closedness give a solution on the union of the grids. For fixed $k$ there are only finitely many choices in the third test, so this test is closed too.

The Lipschitz bounds give continuous extensions to $Q$. Midpoint concavity implies concavity by continuity, and (10) holds everywhere by continuity. The positive sets of the extensions are convex and open in the ambient space since their values are nonpositive on the cube boundary. Inequality (10) excludes every forbidden word. For each prescribed nonempty word, an accumulation point of its witnesses as $k$ tends to infinity has exactly its labels. The exterior supplies the empty word.

This gives the form $exists N forall m$ with computable matrix. For unrestricted dimension quantify $d$ along with $N$. Dimension zero is elementary and can be absorbed by taking products. This proves the upper bound in Theorem 6. #done


#new[12][A single code for a finite specification]
#sub[Marking changes of candidate]
For a computable predicate $R$, at stage $s$ find the least $a lt.eq s$ such that $R(e,a,b)$ holds for all $b lt.eq s$. Take $s+1$ if none qualifies. This sequence is nondecreasing. A true witness eventually bounds it, and an eventual constant passes every test. Hence there are only finitely many changes exactly if $exists a forall b thin R(e,a,b)$.

Program a deterministic machine to run these finite stages forever and spend one step in a marking state at each change. Use §8 without a halting restriction. Let $J$ consist of the tiles with the marked head at their center. Before imposing the finiteness test, the seeded tiling is unique, total and uniformly computable by finite simulation. The marked sites are finite exactly for the positive inputs.

Proposition 3 and the finite disjunction of §1 give the disjunctive truth-table lower bound in dimension three. For a many-one reduction we must produce *one exact code* without knowing whether marks stop.

#sub[Separating two extra labels]
Let $L$ be the original labels, $W subset.eq 2^L$ the words satisfying the universal rules, including the empty word. Each existence requirement asks that the labels in some $tau subset.eq L$ occur together. This holds here since a prescribed negative sign is presence of the negative label. Let $Delta$ be a downward closed family containing every $tau$ and the empty set. A nerve consists of all sets of labels occurring together, possibly with other labels.

#note[
*Lemma 8.* Adjoin two labels $P,N$ and form the exact code
$ cal(B)(W,Delta) = W union {sigma union {P}: sigma subset.eq L}
  union {sigma union {N}: sigma in Delta}. quad (11) $
Every open convex realization gives a model of the specification on a separating hyperplane. If a bounded open convex model in dimension $d gt.eq 1$ has nerve $Delta$, the code (11) has a bounded open convex realization in dimension $d+1$.
]
Both new labels occur and never together. Separate them by an affine hyperplane with one in each open half-space. On this hyperplane all words belong to $W$. For each $tau$ there are points with exact words $tau union {P}$ and $tau union {N}$. Their joining segment crosses the hyperplane while retaining $tau$. This proves the first assertion.

The second assertion permits prescribed words of $W$ that never occur in the original model. They will be added in separate small patches, all away from the hyperplane.


#new[13][Realizing all three parts of the code]

Use the continuous concave margins $f_i$ of §10 on all of $RR^d$. In coordinates $(p,t)$ take the open ellipsoid
$ K = {(p,t) : epsilon norm(p)_2^2 + (t-1)^2 < (1+delta)^2}. $
Inside $K$ begin with the inequalities $f_i(p)+M t>0$. Give $P,N$ the conditions $t>0,t<0$, respectively. Nothing occurs outside $K$. On $t=0$ all words belong to $W$. For $t<0$ the original labels form a face of $Delta$. For $t>0$ any subset is permitted with $P$.

Choose $M$ large enough for all original inequalities to hold near $(0,2)$, including those for empty regions. Select a point $p_sigma$ of simultaneous membership for every $sigma in Delta$. Take $delta>0$ so small that those inequalities remain strict over $p_sigma$ on $[-delta,0]$ and the upper pole is still in the full-label neighborhood. Then take $epsilon>0$ so small that the lower boundary over each $p_sigma$ has negative height. The required inequalities hold strictly there.

#block(width:100%,height:115pt,above:12pt,below:3pt)[
 #place(top+left,dx:6pt,dy:2pt,ellipse(width:204pt,height:109pt,fill:light,stroke:0.9pt+accent))
 #place(top+left,dx:8pt,dy:91pt,line(end:(206pt,0pt),stroke:0.7pt+ink))
 #place(top+left,dx:94pt,dy:38pt,text(fill:accent,size:15pt)[$P$])
 #place(top+left,dx:99pt,dy:94pt,text(fill:accent,size:11pt)[$N$])
 #place(top+left,dx:48pt,dy:13pt,line(end:(120pt,0pt),stroke:1pt+ink))
 #place(top+left,dx:68pt,dy:6pt,line(end:(80pt,0pt),stroke:1.8pt+gold))
 #place(top+left,dx:76pt,dy:108pt,line(end:(64pt,0pt),stroke:1pt+ink))
 #place(top+left,dx:177pt,dy:74pt,meta(size:8.5pt)[$t=0$])
 #place(top+left,dx:233pt,dy:4pt,box(width:214pt)[
   #set par(justify:false,leading:.37em)
   #lbl[TWO NESTED CUTS]\
   #meta(size:9.6pt)[The lower edge of the top patch removes the unwanted original labels. The smaller cut in orange removes $P$ alone. Both cuts occur where all original inequalities were strict. The patch at the bottom produces a face with $N$.]
 ])
]
#caption[A schematic section. Distinct prescribed words use disjoint patches of the ellipsoid.]

The boundary patches contain infinitely many exposed points as $d gt.eq 1$. Assign distinct ones below to the faces of $Delta$, and two lists above to all subsets of $L$ and to all words of $W$. Moving a supporting plane slightly inwards cuts off an arbitrarily small cap by compactness and strict convexity. Choose the closed caps disjoint and inside the indicated neighborhoods away from $t=0$.

At a cap for $sigma$, intersect each original label outside $sigma$ with the open half-space retaining the rest of the ellipsoid. The cap, including its cutting plane inside $K$, now has original word $sigma$. The lower list gives $sigma union {N}$, and the first upper list gives all $sigma union {P}$.

For the second upper list cut a smaller cap from $P$ alone, with its closure away from the first cutting plane inside the larger cap. This exposes exactly $sigma in W$ where $P$ was removed. No other word is created, even on either plane. This proves Lemma 8. #done


#new[14][Computing positive intersections]
Every $a_n$ for the run in §12 is computable even on negative inputs. Use an open box $|P_i|<B$ in the chart $g(P)=1$, for a rational $B$ large enough for all prescribed witnesses. They can be chosen before the run. Make two changes to the source only.

+ In $S_E$ keep $t>0$ and impose $v>2n t-n^2$ for all integers $n gt.eq 0$. These tests are locally finite, include the exclusion at $n=1$ and are preserved by inverse dilation by using the source test at $k n$. In $S_G$ absence of $S_E$ still implies $v lt.eq t^2$. Uniqueness in §6 used only $S_G$ and this inequality. Both hold too at the preimage of an incoming color, so §7 still applies. The common interior points remain valid.
+ Put $H=D inter {w<1/T}$ for a positive integer $T$. This contains the required axis. At a tile test near $n$, the ratio $1/w=g_x t+g_y v+g_w$ is bounded above in terms of $n$. For any finite set of marked indices a sufficiently large $T$ excludes their tests from $H$.

Omit $H$ for now. Homogenize the box by $g>0$ and $|P_i|<B g(P)$. Any intersection is given by finitely many strict linear rows and finitely many blocks, pulled back linearly to the original coordinates. Each block requires $W>0$ and the conditions below, indexed by integers.
#align(center)[
#set text(size:10.7pt)
#table(columns:(.45fr,3.6fr),align:(left+horizon,left+horizon),stroke:none,inset:5pt,
 fill:(x,y)=>if calc.even(y){light}else{rgb("#f5f8f7")},
 [$G$],[$X>W/2$, $Y>(2n+1)X-(n(n+1)+1/100)W$ for $n gt.eq 0$],
 [$C_a$],[$G$ and $Y>2n X-(n^2-1/10)W$ for $n gt.eq 1$ with $a_n eq.not a$],
 [$E$],[$X>0$, $Y>2n X-n^2 W$ for $n gt.eq 0$])
]
The first envelope is the chord interpolant of §6 after normalization and subtraction of $1/100$. The shifts and intermediate states require only composition with linear maps.

#theorem[Lemma 9][Finite character][In any finite dimension, a system of this form has a strict solution if every finite subsystem does.]

Induct on dimension. The empty system is immediate and a nonempty homogeneous strict system is finitely infeasible in dimension zero. Normalize solutions of increasing truncations to unit length, passing to a nonzero limit $R$ on a subsequence. It satisfies all weak comparisons. To construct $R+lambda Q$ for small $lambda>0$ retain on $Q$ each single row tight at $R$. In each block with $W(R)>0$ only finitely many rows matter near $R$ by the quadratic tails. Retain just the tight ones. When $W(R)=0$ the weak rows force $X(R)=0$ and $Y(R)gt.eq 0$ by the unbounded positive slopes. Two cases remain.


#new[15][Finite character and the limiting nerve]
If $Y(R)=0$ in such a block, its three coordinates vanish at $R$. Keep the full block on $Q$. If $Y(R)>0$, keep only $W>0$ and $X>W/2$ or $X>0$ as appropriate. For such a $Q$, the ratio $X/W$ at $R+lambda Q$ is fixed and $Y/W$ tends to positive infinity as $lambda$ decreases to zero. Every remaining row of this block then holds simultaneously.

Each retained linear row vanishes on $R$, and each retained block kills $R$ in all three coordinates. The residual conditions descend to the quotient by the span of $R$. Every finite part there is feasible by projecting a solution of that finite part upstairs. Induction supplies a solution, which we lift to $Q$. There are only finitely many blocks and single rows, so one sufficiently small positive $lambda$ works. This proves Lemma 9. #done

#sub[Two terminating searches]
Search for an infeasible finite truncation by rational linear elimination. In parallel search rational vectors for a solution. At a given vector we know every ratio and can truncate the decreasing quadratic tails once all bounds are below $Y/W$ and decreasing. Only finitely many colors are needed. The strict system is open by local finiteness, hence a solution implies a rational one. Lemma 9 proves that one search succeeds.

For a query including $H$, decide the other conditions inside $D$ first. If the resulting region $A$ is nonempty, it meets $w<1/T$ for all large $T$ exactly when
$ overline(A) inter {w lt.eq 0} eq.not emptyset. quad (12) $
This follows by compactness of the closed box and approximation from $A$. Its closure is obtained by weakening every row, since moving towards a strict point makes all rows strict.

Test the weak rows with $w lt.eq 0$, $g(P)=1$. Infeasibility has a finite witness by compactness. For feasibility enumerate $m gt.eq 1$ and for each block choose either $W=X=0$, $Y gt.eq 0$ or $W>0$, $0 lt.eq X lt.eq m W$. In the latter branch test through $2m+3$. Later right sides are below the lower bound from the zeroth row. These finite rational linear tests suffice, and a weak solution admits such a common $m$. The two searches decide (12).

#sub[One input instead of a list]
Compute $W$ by the universal Boolean tests and $Delta$ by these nerve tests. The finite family of intersections stabilizes at a single sufficiently large $T$ by monotonicity. Every positive witness is included even if there are infinitely many marks. Output (11). Positive inputs admit $T$ large enough for stabilization and all marks, giving a four-dimensional model. Every realization recovers a valid run by the separating slice and §5. This proves Theorem 6. In fact every positive output has minimum dimension four since Lemma 4 requires the separating slice to have dimension at least three. #done


#new[16][Coding choices among trees]

An oracle $Z$ *presents* an open set if a program using $Z$ enumerates rational open boxes with that set as union. No negative membership test is supplied. For a finite family we ask for all the enumerations. Claims of computability here are nonuniform. For instance a program may depend on the realization. The ordinary computable case uses no oracle.

A binary tree is a prefix-closed set of finite binary strings. A path is an infinite binary sequence whose every finite prefix belongs to the tree.

#note[
*Theorem 10.* From a uniformly computable sequence $(T_a)_(a gt.eq 0)$ of binary trees one can effectively construct one finite code $C$. It is open convex exactly if some tree has a path, and then its minimum dimension is four. For every oracle $Z$ the following are equivalent.

+ $Z$ computes a path in some $T_a$.
+ $C$ has a $Z$-presented open convex realization in dimension four.
+ $C$ has a $Z$-presented open convex realization in some finite dimension.
]
The output list must be independent of the chosen tree and path. To achieve this, we first strengthen the nerve computation.

#sub[Uniform finite dependence]
In §14 the only variable part of each color block is the decision for each $n$ to include the extra raised tangent. Allow an arbitrary binary sequence of decisions independently at each different pullback map. Blocks with the same map can be merged by taking the union of the extra rows.

There is a fixed finite list of possible maps independent of alphabet size. Use the four projections in §3, composed when needed with inverses of the finitely many first updates or full two-step maps. Sign tests, chart and a sufficiently large box for all required witnesses are independent of the alphabet. Only state names, their multiplicities and the tile rules vary.

The procedure in §15 terminates on every assignment of binary sequences. The proof of termination used neither their computability nor any consistency between them. Each run reads finitely many bits. By compactness there is a uniform finite bound on the indices read.

This bound is effective. Explore each computation in rounds, branching on unread bits and remembering previous answers. If this finitely branching tree had infinitely many nodes, it would have an infinite branch consistent with some assignment, contradicting termination. Running all the finitely many conjunctions yields a bound $K$, including queries with $H$.

Thus only $a_1,dots,a_K$ are needed for the eventual nerve. Form the merged bits on that prefix and extend arbitrarily. This finite dependence assertion concerns the nerve alone.


#new[17][Choosing a path and building a model]
#sub[Keeping choices away from the initial prefix]
Give the machine of §8 a read-only track preserved vertically. In the initial row require fixed padding of length $K+5$ starting at the origin, then a unary string of length $a$, a delimiter and arbitrary infinite binary data. These are finite nearest-neighbor tests. Use consecutive position tags for padding and separate symbols for the unary part, the delimiter and the bits.

An endless unary part also passes the local tests. Mark exactly the initial-row tiles with unary centers. The finiteness condition now forces a delimiter. Start with blank work tape and the initial head. Let the deterministic machine read $a$ and check all successive prefixes of the bits, including the empty prefix, for membership in $T_a$. At the first failure it enters a forbidden halting state. The uniform decision program ensures each check finishes.

#note[
The tile at $(i,j)$ depends at initialization on cells no farther right than $i+j+1$, by the radius-one rule and the recorded triple. If $2^i 3^j lt.eq K$ this lies inside the padding. All other positive integers up to $K$ carry the fixed spare.
]
Thus the common prefix is computable by finite simulation. It determines the eventual nerve $Delta$ for every valid run. Even if there is no run, use that prefix and an arbitrary extension for the nerve tests. All positive witnesses are insensitive to the colors, so $Delta$ contains them. Output (11) with the universal rules of this instance.

Every realization yields a valid run by Lemma 8 and Proposition 3. Every path supplies a run with finitely many marks, hence a four-dimensional model. Its dimension is sharp as in §15.

#sub[Presenting that model from the path]
A $Z$-computable path and the fixed integer $a$ compute all the symbols. A sufficiently large threshold $T$ may be included in the finite program.

Use linear slacks for the source inequalities. In each block keep the slack $W$ and divide indexed slacks by $(n+1)^2$, replacing omitted optional rows with $W$. They converge effectively to $W$ uniformly on each bounded box by the coefficients in §14. Their infimum including the limit and the remaining finite constraints is a computable concave function relative to $Z$. It is positive exactly in the region and has an effective Lipschitz bound.

Use these functions in Lemma 8. The ellipsoid parameters and finitely many cutting planes may be taken rational. Indeed the closed caps have room between them, and strict neighborhoods at exposed points persist under small perturbations. These choices may be included in the program. Enumerate small rational boxes with verified positive margins, using the local Lipschitz bounds. Such boxes cover each region.


#new[18][Recovering a path from open sets]

#sub[Three facts in finite dimension]
*Compact convex choice.* A nonempty closed convex subset of a known compact rational box with relatively enumerable open complement in $Z$ has a $Z$-computable point. Its projection onto one coordinate is a compact interval. Exclusions of closed rational subintervals can be enumerated by finding finite covers of the corresponding compact slabs by the complement.

If the projection is a singleton, find arbitrarily short rational neighborhoods containing it by excluding the remaining slabs. Otherwise choose a rational point in its interior. Intersect with the chosen computable coordinate slice and repeat. The complement remains enumerable by computable substitution. There is no need to decide the singleton case uniformly.

*Separators.* Two nonempty disjoint $Z$-presented open convex sets have a separating affine form with $Z$-computable coefficients. Impose weak sign inequalities at all rational points enumerated inside the two opens, and unit margin at two chosen rational interior points, one on each side. These are closed linear conditions with enumerable open violations relative to $Z$. A sufficiently large coefficient box exists by separation and scaling. Apply compact convex choice. Density gives weak signs throughout and nonconstancy makes the signs strict by openness.

*Linear equations.* A consistent finite system of equations with $Z$-computable real coefficients has a dense set of $Z$-computable solutions. Fix a nonsingular minor of the actual rank and take rational free coordinates. The finite choice of minor may be nonuniform. Pulling back enumerable open sets by computable affine maps preserves their presentations, by enumerating rational boxes mapped inside generating boxes.

#sub[Computing the actual grid]
Separate $P,N$ and parametrize their separating slice computably in $Z$. Choose separators for the sign pairs there. Lemma 4 gives a $Z$-computable $F$ since the coefficients of the total in the independent coordinate basis follow by solving linear equations. The seed equations have a solution inside the required open cone, so we can choose a $Z$-computable one.

In each affine $q=0$ slice of Lemma 5 take three $Z$-computable witnesses in the relatively open chambers $0,4,8$ with $t^+$ present. Existence follows from the strict bracketing witnesses. Appendix A applies to this very triangle. The point of concurrence in its plane is the intersection of the independent separators for $r,s$, found by solving two linear equations. Rescale positively to obtain $Y_nu$. No algorithm for computing closures of open sets was used.

The normalized points in §5 are now $Z$-computable. Exactly one color contains each grid point. Wait for a rational box containing it strictly, in parallel over all colors. The successful test computes the tile. Read the delimiter and the path in the initial row. This proves Theorem 10. #done


#new[19][How much power does a realization need?]

#note[
*Theorem 11.* The oracles that suffice to present every open convex code are exactly those computing a path through every infinite computable binary tree. These are called oracles of PA degree. A single code of minimum dimension three requires this power in every dimension. There is also an effective construction of one of minimum dimension four.
]

#sub[An upper bound for every realizable code]
Fix $d,N$ as in §11. Enumerate the scalar grid variables once. For each variable in $[-2d,1]$ encode its value by nested closed bisections. Use a computable schedule visiting every variable infinitely often. A binary string of length $m$ is a node if its interval constraints together with the stage $m$ test are feasible. Variables outside that grid simply have the original bounds and the selected interval constraints.

The tests are decidable and nested. A full solution gives a path, so this computable binary tree is infinite. Conversely every infinite path determines a full solution by shrinking intervals and closedness of each finite-stage test. The path computes the grid values and the known Lipschitz bound gives the continuous extensions. Their positive sets inside the cube have enumerable open presentations relative to the path. The construction preserves the possible dimension.

#sub[One tree that suffices]
Enumerate programs $Phi_i$. The binary tree $D_0$ of strings $s$ satisfying
$ s(i) eq.not Phi_i(i) quad "if " i<|s| " and the computation ends in at most " |s| " steps" $
is infinite and computable. Its paths are binary diagonally noncomputable functions. Such a function computes a path in any infinite computable binary tree. From a prefix with infinitely many extensions, form the index of a program ignoring its input and searching both children for a level with no extension. It outputs the first child bit found dead. The diagonal bit at this index gives an infinite child, including when both children are infinite. No computable function can be a path through $D_0$, by its own index.

Apply Theorem 10 with every $T_a=D_0$. This gives the four-dimensional assertion. For dimension three take the exact code of any unaugmented source model of §17 for a chosen path and a sufficiently large threshold. Every realization satisfies the specification. Apply §18 directly, omitting the initial separation of $P,N$. Lemma 4 requires dimension at least three. The upper bound applies to that very code. This last existence argument does not give an effective list of its words. #done

#caption[The characterization of PA degrees by paths is classical. For terminology see #ref("https://math.berkeley.edu/~slaman/papers/low_bounds.pdf#page=4",[_Low upper bounds of ideals_, §2]). The diagonal argument above spells out the property being used.]


#new[20][When an effective presentation exists]

#note[
*Theorem 12.* Recognition of codes with a computably enumerable open convex realization is $Sigma^0_3$-complete under computable many-one reductions with no dimension bound, and separately for each fixed $d gt.eq 4$. Hardness holds even for inputs promised ordinary realizations of minimum dimension four.
]
Here $Sigma^0_3$ denotes predicates $exists a forall b exists c thin R(e,a,b,c)$ with a computable matrix.

#sub[Upper bound]
Choose programs enumerating rational open boxes, and the dimension as necessary, by initial existential quantifiers. Ignore syntactically invalid outputs.

+ For two enumerated boxes for one label and closed rational subboxes strictly inside them, require the hull of the subboxes eventually to be covered by boxes of that label. This is equivalent to convexity by compactness and by choosing subboxes around any two points.
+ For each forbidden nonempty word require every closed rational box strictly inside one enumerated box for each active label eventually to be covered by boxes of the other labels. A counterexample point has a whole such small box around it. Conversely a covered compact box has a finite subcover.
+ For each prescribed word choose a nonempty compact rational box strictly inside one enumerated box for each active label, with the finite stages showing this. Require no stage to cover the compact box by inactive labels. This gives a witness by compactness, even for the empty word, where active tests are vacuous.

Finite cover tests reduce to rational linear comparisons. The hull is given by convex weights on finitely many vertices. To find an uncovered point choose one failed comparison in each covering box. After finitely many initial existential choices only a universal then existential test remains.

#sub[Lower bound]
For $R$ form a computable tree of binary blocks separated by $hash$. Every block, completed or unfinished, must be a node of $D_0$ in §19. The first completed block has length $a$. A separator ending subsequent block $b$, starting at zero, requires some $c$ at most that block’s length with $R(e,a,b,c)$. Encode the tree with two-bit symbols, retaining partial pairs only if legally completable.

An endless first block always gives a path. A computable path has infinitely many separators since a last infinite block would compute a path in $D_0$. Hence it gives $a$ with $forall b exists c thin R(e,a,b,c)$. Conversely for such $a$ use a node of length $a$, search for each witness $c$ and take a node of $D_0$ of length $c$ by finite search. This path is computable. Apply Theorem 10 with the same tree repeated. Every output has minimum dimension four and the effective ones are exactly the positive inputs. Products with open intervals preserve effectiveness. #done


#new[A][Six concurrent separators]

We use the pencil fact of D’Ambrosio [4, Lemmas 2–3]. Here is a verification using the extreme values on a cyclic list. Six distinct lines through zero in the source plane divide its circle into twelve chambers separated by twelve rays. On a ray precisely one sign is absent. At the origin all six are absent. Assume an open convex domain realizes only these sign patterns and witnesses every strict chamber, with a convex open set for each signed label.

#sub[Reduction to a plane]
Choose witnesses for chambers $0,4,8$ in cyclic order. On each side of their triangle the endpoints retain two signs. These allow just the five consecutive chambers and the four intervening rays. Each remaining pair has a nonempty closed absence interval on that side, as the opposite open signs occupy disjoint end intervals. Two such intervals cannot intersect since two zeros force all zeros. Traversal therefore visits all five chambers. All twelve occur in the triangle. Its vertices cannot be collinear since two affine signs on a line cannot display four strict combinations.

#sub[Extremal ray positions]
On each separator in this plane take a point carrying each of the two opposite ray words. Join witnesses from neighboring chambers to obtain these points, retaining the five common signs at the crossing. Between the opposite ray points each other separator is crossed exactly once. The ray words occupy relatively open end intervals by convexity. A nonempty closed interval $I$ of all-zero words remains and contains every crossing. Record the two endpoints of each $I$, one per ray, in cyclic order.

Choose a linear functional taking distinct values on distinct records. Mark the maximizing positions. We claim that at least four lines are marked. Otherwise every marked interval is nontrivial, since a singleton would force all lines through its point, a maximizing endpoint on each. Each nontrivial interval has at most one marked end. There would be at most three marked positions.

Take a maximal consecutive marked block. Its two unmarked neighbors bound an arc of at most five ray positions including themselves. One strict sign is common to all these rays since at most five indices vanish or change. Fix a marked ray in the block with line $L$. Choose points of the two bounding ray words on their lines close enough to their recorded endpoints to have value below the maximum. Their segment retains the common sign and crosses $L$, since its ends have opposite signs for that index. This crossing has lower value, so on $L$ it lies in the direction from the marked point into $I$. The marked point belongs to the closure of the common sign region. Moving from it towards the crossing therefore enters that open convex region immediately, contradicting the all-zero interval.

Apply the claim also to the negative functional. The maximizing and minimizing points each belong to four or more lines. They share two lines and hence coincide. Thus all endpoints coincide and every ray word occurs right up to the crossing.


#new[B][Rank and verification scope]

#sub[Completing the pencil argument]
The first two planar separators have independent linear parts on the plane just obtained. Translate the three chamber witnesses by a common small vector parallel to the joint zero flat of these separators in the full domain. Openness retains their chamber words. The planar argument puts the translated crossing on all six separators. Hence each affine form vanishes on a relatively open piece of the common zero flat of the first two. It vanishes on the entire flat and belongs to their span. This establishes rank two in every ambient dimension, as required by Lemma 4. #done

#sub[What can be checked independently]
The folder includes the human-readable argument, an executable compiler for the word conditions and a separate check of the alternating instance. The latter uses exact arithmetic for incidence, rank, cyclic sign patterns and the prescribed witnesses. Boundary probes supplement the argument in §§6–7.

Lean files check individual parts of the argument. They include the homogeneous cone update, the lifted quadratic sequence, exclusion by inverse dilation, extraction of a tiling from the calibrated hypotheses and results about the source sets. See the verification log for the precise statements. The full recognition and presentation theorems are proved mathematically. There is no end-to-end formal proof here.

#sub[References]
#let bib(i,body)=block(above:6pt,below:6pt)[#grid(columns:(23pt,1fr),align:(left+top,left+top),text(fill:accent,weight:600)[#i],body)]
#bib([1])[A. Chen, F. Frick and A. Shiu. #ref("https://arxiv.org/abs/1803.11516",[Neural codes, decidability, and a new local obstruction to convexity]). See Question 4.5. Their undecidability theorem concerns good covers.]
#bib([2])[A. Kunin, C. Lienkaemper and Z. Rosen. #ref("https://arxiv.org/abs/2002.03542",[Oriented matroids and combinatorial neural codes]). See §§5–6.]
#bib([3])[B. Bukh and R. A. Jeffs. #ref("https://arxiv.org/abs/2207.06290",[Planar convex codes are decidable]). _SIAM Journal on Discrete Mathematics_ *37* (2023), 951–963.]
#bib([4])[I. D’Ambrosio. #ref("https://hexagonmath.org/2612.05265v1",[A convex neural code with no open polyhedral realization in any dimension]). Hexagon 2612.05265v1, 21 December 2026. #ref("https://doi.org/10.5281/zenodo.25471659",[Archived version]). This preprint reports substantial AI assistance. We use its pencil, calibration and projection ideas.]

#v(7pt)
#meta(size:9.2pt)[This AI-generated research draft is intended for independent mathematical review. It has not undergone external peer review. The result relates to #ref("https://lefttosolve.com/p/neural-code-convexity-decidable",[LeftToSolve’s convex-code decision problem]). No platform acceptance or claim of priority is implied.]
