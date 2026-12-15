# Sharp degree costs for matched positive polynomial integrals

Working supplement to *Positive polynomial integrals for rational linear forms in e + pi*. This draft accompanies the [original preprint](paper.pdf). The two-term construction in §1 has accompanying Lean code. The asymptotic results in §§2–4 are paper proofs.

Put $s=e+\pi$, $w(x)=e^x+4/(1+x^2)$ and $I(P)=\int_0^1 wP$. Write $A(P)=\sum_{k\ge0}(-1)^kP^{(k)}(1)$. For a rational polynomial, matching with coefficient $a$ means $A(P)=P(i)=a\in\mathbb Q$. In this case $I(P)=as+b$ with $b\in\mathbb Q$, by polynomial division and integration by parts.

For $\sigma=\pm1$ let $c_d^\mathcal C(\sigma)$ be the infimum of $I(P)$ over matched rational polynomials with $a=\sigma$ in either of two cones:

* $\mathcal B_d$ consists of nonnegative rational combinations of $x^j(1-x)^{d-j}$ for $0\le j\le d$.
* $\mathcal P_d$ consists of all rational polynomials of degree at most $d$ nonnegative on $[0,1]$.

Take an empty infimum as $+\infty$. These are thresholds for $I(P)/|a|$, invariant under primitive reduction. Small thresholds alone do not bound the primitive value from above.

## 1. A two-term repair

Write $B_{jh}=x^j(1-x)^h$. For even $j\ge4$ and $B_{jh}(i)=a$ real, put
$$
U=B_{jh},\qquad V=\tfrac12 B_{j+1,h+2}.
$$
Then $U(i)=V(i)$ since $i(1-i)^2=2$. The recurrence $a_0=1,\ a_{n+1}=1-(n+1)a_n$ for $a_n=A(x^n)$ gives $(-1)^na_n\ge\lfloor n/2\rfloor$ by induction. Expanding the binomial gives
$$
(-1)^j A(B_{jh})\ge 2\cdot2^h \qquad(j\ge4).
$$
Thus $A(V)<a<A(U)$ since $|a|=2^{h/2}$. The rational number $t=(a-A(V))/(A(U)-A(V))$ lies in $(0,1)$, and $P=tU+(1-t)V$ is matched. Also $0\le P\le U$ on $[0,1]$. Hence $I(P)\le 7j!h!/(j+h+1)!$.

For $j=h=4m$, divide by $4^m$ to obtain coefficient $(-1)^m$, degree $8m+3$ and
$$
0<I(P/4^m)\le \frac{7}{4^m(8m+1)\binom{8m}{4m}}\le\frac7{1024^m}.
$$
The last bound follows directly from $x(1-x)\le1/4$. This replaces the correction in the earlier family. Its reduced denominator need not be the same.

## 2. Sharp Bernstein asymptotics, including parity

**Theorem.** Put $\lambda=1+\sqrt2$, $p=\lambda^{-1}$, and let $\eta_d=1$ for even $d$ and $\eta_d=1/\sqrt2$ for odd $d$. For either sign,
$$
c_d^\mathcal B(\sigma)\sim
\frac{w(p)\sqrt{2\pi p(1-p)}}{\eta_d\sqrt d\,\lambda^d}.
$$

**Lower bound.** Write $h=d-j$, $r_j=2^{h/2}$ and $J_j=I(B_{jh})$. The phase at $i$ is $(3j-d)\pi/4$, so $|\Re B_{jh}(i)|\le\eta_d r_j$. By nonnegativity of the coefficients, any admissible polynomial costs at least $\min_j J_j/(\eta_d r_j)$.

Let $X_j$ have beta distribution with parameters $j+1,h+1$, and let $Z$ be binomial with parameters $d,p$. The beta integral gives exactly
$$
\frac{J_j}{r_j}=\frac{\mathbb E w(X_j)}
{(d+1)\lambda^d\Pr(Z=j)} .
$$
For $j=pd+O(1)$, the expectation tends to $w(p)$ by the beta mean and variance, and the probability is asymptotic to $1/\sqrt{2\pi d p(1-p)}$ by Stirling's formula. The binomial mode is itself in this range by the ratio of adjacent probabilities. A minimizing index must satisfy $j/d\to p$: outside any fixed neighborhood, Chebyshev's inequality bounds each probability by $O(1/d)$, while $3\le w\le7$. Along a minimizing sequence the beta expectation thus still tends to $w(p)$, and the modal bound proves the lower estimate.

**Upper bound before exponential matching.** Set $k=0$ for $\sigma=1$, $k=4$ for $\sigma=-1$. For even $d$ choose $j=pd+O(1)$ with $3j-d\equiv k\bmod 8$, and set $U=B_{jh}/r_j$. For odd $d$ choose $3j-d\equiv k+1\bmod8$ in the same range, and take
$$
U=\tfrac12\left(\frac{B_{jh}}{\eta_d r_j}
+\frac{B_{j+2,h-2}}{\eta_d r_{j+2}}\right).
$$
These choices exist since 3 is invertible modulo 8. In the odd case the two phases are $k\pm1$ in units of $\pi/4$, and $\eta_d r_j$ is rational since $j$ is even and $h$ odd. In both cases $U(i)=\sigma$ and $I(U)$ has exactly the asserted leading term.

**Repair at negligible cost in the same degree.** Integration by parts gives the useful identity
$$
A(F)=\int_{-\infty}^1 e^{x-1} F(x)\,dx.
$$
For $B_{jh}$ the part with $x\le0$ has sign $(-1)^j$ and magnitude between $d!/e$ and $d!$, by comparing $u^j(1+u)^h$ with $u^d$ and $(1+u)^d$ at $u=-x$. The remaining part has magnitude at most 1. Thus $|A(U)|=O(d!\,2^{-(1-p)d/2})$.

If $A(U)=\sigma$ no repair is needed. Otherwise choose $l=(d-2)/2+O(1)$ with $(-1)^l$ the sign of $\sigma-A(U)$, and set
$$
R=(1+x^2)x^l(1-x)^{d-2-l}.
$$
Then $R(i)=0$, $R\in\mathcal B_d$ by degree elevation, and the negative half-line contributes magnitude at least $d!/e$ with the desired sign, by the $x^2$ term. The part on $[0,1]$ is bounded by 2. Hence $t=(\sigma-A(U))/A(R)$ is rational and nonnegative for large $d$, with $t=O(2^{-(1-p)d/2})$. The matched polynomial $U+tR$ has repair cost
$$
tI(R)=O(2^{-d-(1-p)d/2})=o(\lambda^{-d}/\sqrt d).
$$
Indeed $R=O(2^{-d})$ uniformly by $x(1-x)\le1/4$, and $\log\lambda=H(p)+(1-p)\log(2)/2$, where $H(p)=-p\log p-(1-p)\log(1-p)<\log 2$. This proves the equivalent, including its constant. At most three nonzero degree-$d$ Bernstein coefficients are needed for $R$ after elevation.

## 3. Pointwise positivity has a different exponential rate

**Theorem.** Put $\rho=\lambda+\sqrt{\lambda^2-1}=4.6115\ldots$. For either sign,
$$
c_d^\mathcal P(\sigma)=\Theta(\rho^{-d}).
$$

Let $z=-1+2i$ and choose $\zeta$ satisfying $\zeta+\zeta^{-1}=2z$ with $|\zeta|>1$. Then $|\zeta|=\rho$: adding $|z\pm1|=|\zeta\pm1|^2/(2|\zeta|)$ gives $\rho+\rho^{-1}=2\lambda$.

**Lower bound.** Expand $F(y)=P((1+y)/2)$ in second-kind Chebyshev polynomials $U_k(y)$. Orthogonality follows by substituting $y=\cos\theta$ and using $U_k(\cos\theta)\sin\theta=\sin((k+1)\theta)$. Every coefficient is bounded in absolute value by
$$
\frac{2}{\pi}\int_{-1}^1 F(y)|U_k(y)|\sqrt{1-y^2}\,dy
\le\frac4\pi\int_0^1 P(x)\,dx
\le\frac4{3\pi}I(P).
$$
Since $U_k(z)=(\zeta^{k+1}-\zeta^{-k-1})/(\zeta-\zeta^{-1})$, summing a geometric series gives $1=|P(i)|\le C\rho^d I(P)$.

**Upper bound with exact rational matching.** Write $C_k(x)=T_k(2x-1)$ using first-kind Chebyshev polynomials. Solve over the reals
$$
u C_d(i)+v C_{d-1}(i)=\sigma .
$$
The two columns divided by $\rho^d,\rho^{d-1}$, respectively, have determinant tending to $-\sin(\arg\zeta)/4\ne0$ by $C_k(i)=(\zeta^k+\zeta^{-k})/2$. Thus for sufficiently large $d$ the system is invertible, has rational entries in real and imaginary coordinates and yields rational $u,v=O(\rho^{-d})$. Set
$$
L=|u|+|v|,\qquad W=uC_d+vC_{d-1}+L(1+x^2).
$$
Then $W(i)=\sigma$ and $0\le W\le3L$ on the interval.

For $k\ge1$ all roots of $C_k$ lie in $(0,1)$ and its leading coefficient is $4^k/2$, so for $r\ge0$,
$$
4^k r^k/2\le(-1)^k C_k(-r)\le 4^k(1+r)^k/2.
$$
The integral formula for $A$ gives $|A(W)|=O(L4^d d!)$. To correct its discrepancy use
$$
R_\pm=(1+x^2)(1\pm C_{d-2}).
$$
These vanish at $i$ and take values in $[0,4]$ on the interval. The negative half-line contribution to $A((1+x^2)C_{d-2})$ has magnitude at least $4^{d-2}d!/(2e)$ and fixed sign there. The other contribution is bounded by 2. As $A(1+x^2)$ is fixed, $A(R_+)$ and $A(R_-)$ therefore have opposite signs and both have magnitude $\gg4^d d!$ for large $d$. Choose the sign allowing $t=(\sigma-A(W))/A(R_\pm)\ge0$. This rational $t$ is $O(\rho^{-d})$ since $1/(4^d d!)=o(\rho^{-d})$. Now $W+tR_\pm$ proves the claimed upper bound.

## 4. Inverting the cost and reducing support

For a rational pair $(a,b)$ with $a\ne0$ and $as+b>0$ let $\epsilon=(as+b)/|a|$, $D_\mathcal C(a,b)$ the least representing degree, and $X=\log(1/\epsilon)$. As $\epsilon\to0$,
$$
D_\mathcal B(a,b)=\frac{X-\tfrac12\log X}{\log\lambda}+O(1),
\qquad D_\mathcal P(a,b)=\frac{X}{\log\rho}+O(1).
$$
Indeed, representation forces $c_d^\mathcal C(\operatorname{sgn}a)\le\epsilon$. Conversely, above a fixed degree a strict inequality suffices: take a witness below the target, multiply by $|a|$ and add a positive rational constant output. Such a constant output is obtained by adding one fixed witness of each sign, then rescaling. This addition preserves the degree bound. Taking logarithms in §§2–3 and rounding by a bounded number of degrees proves the formulas. In particular $D_\mathcal B/D_\mathcal P\to\log\rho/\log\lambda$ along any such sequence. There is no claim here about how to produce a sequence with small primitive values.

**Finite-degree refinement.** For $\mathcal B_d$, the infimum, whenever feasible, is attained by at most three degree-$d$ terms. The linear constraints on nonnegative weights are $A=\sigma$, $\Re P(i)=\sigma$, $\Im P(i)=0$. The objective on this slice is $\sigma s+B$ with rational linear $B$. Allowing real weights first, each nonempty objective sublevel is compact since each basis integral is strictly positive. At an optimum with minimal support the constraint columns on the support are independent: a dependence permits perturbation in both directions, so the objective is constant on that line and one weight can be reduced to zero. Independence implies rational weights and support at most three. Applying the same dependence argument to all four output coordinates gives at most four terms for every prescribed attainable rational pair without increasing degree.

## 5. The degree-40 example is optimal in two senses

Fix the formal pair $(-10416040,61036687)$. Its least Bernstein degree is **40**. Among representations in the common degree-40 basis its smallest support has **four** elements. The claim concerns formal coordinates, without any independence assumption about real constants.

Here are reproducible finite certificates. Let $L=40!$ and $v_{d,j}=(A,C,D,LB)$ be the row of $x^j(1-x)^{d-j}$ in the paper's coordinate convention. Write $y=(-10416040,-10416040,0,61036687L)$. To compute the rows for powers, start with $A_0=1,E_0=-L,T_0=T_1=0$. For $n\ge1$ set $A_n=1-nA_{n-1}$, $E_n=-nE_{n-1}$ and for $n\ge2$ use $T_n=4L/(n-1)-T_{n-2}$. The rows for $x^n$ are $(A_n,\Re i^n,\Im i^n,E_n+T_n)$. Subtracting each next row from its predecessor raises the exponent of $1-x$ by one.

* In degree 39 take the linear functional $f(v)=\det(v_{39,14},v_{39,17},v_{39,20},v)$ with overall sign chosen so $f(y)<0$. The 40 integer tests give $f(v_{39,j})\ge0$ for every $j$. This separates $y$ from the cone. Degree elevation rules out all smaller degrees.
* In degree 40 take the matrix with rows indexed by $13,14,15,20$ in this order. Replacing its $k$-th row by $y$ and dividing the resulting determinant by the original determinant yields the $k$-th positive weight. The four weights are also recorded, after clearing denominators, in [PiEFourTermForty.lean](../../lean/PiEFourTermForty.lean).
* For minimal support, enumerate all subsets of one, two or three of the 41 rows. For each independent subset choose any invertible square column minor, solve for its unique possible weights on those columns and test the signs and all four coordinates. No candidate succeeds. Dependent subsets cannot be minimal, by eliminating a weight along a dependence.

The standalone checker [`node checks/CheckDegree.mjs`](../../checks/CheckDegree.mjs) implements these determinant and sign tests with exact BigInt operations. The two impossibility results have been checked computationally and have no Lean formalization here. The support statement is specific to degree 40; the degree obstruction concerns Bernstein coefficients and does not exclude other pointwise nonnegative polynomials.

## Verification scope

The companion file [PiEBernsteinLift.lean](../../lean/PiEBernsteinLift.lean) proves the signed slope inequalities, the lift with weights in $[0,1]$, a beta-mass bound and the all-$m$ estimate $7/1024^m$ in the existing four-coordinate formalism. The asymptotics, support reduction and inverse degree formulas above are mathematical arguments awaiting independent review. No priority claim is made.
