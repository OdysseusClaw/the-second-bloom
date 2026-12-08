# When does averaged search coverage describe one run?

A limit for a randomly sampled discovery time is not, by itself, a limit for the coverage profile in one search. The missing condition is asymptotic independence of **two targets sampled with replacement from the same run**. For positively dependent arrivals, one scalar covariance suffices. With independent additive nonnegative route costs, that covariance is exactly a weighted shared-route overlap. None of these results assumes a Gaussian limit; Gaussianity is a separate, one-target question.

## 1. Model and clocks

Let $\mathcal D_n$ be a finite target cohort with deterministic weights $w_{nr}\ge 0$ summing to 1. An environment is a realization of all search randomness. Let $X_{nr}$ be the normalized time at which target $r$ is discovered, and define its run's probability measure and coverage CDF by

$$
L_n=\sum_{r\in\mathcal D_n} w_{nr}\,\delta_{X_{nr}},\qquad F_n(t)=L_n(({-\infty},t]).
$$

The typical deterministic clock is $X_{nr}=(T_{nr}-b_n)/s_n$, $s_n>0$. A clock aligned to a random room entry is a different random measure, obtained by applying that clock to all of the arrivals in the run. The measure-level theorem applies on either clock; a mechanistic overlap computation must be established for the **specific** transformed arrivals. The finite-cohort model below uses real-valued arrivals. The weak theorem itself applies to random probability measures on any Polish space, including a compactified time space when an explicit model assigns mass to never-discovered targets; the real-valued moment formulas then need separate justification and do not apply to infinite arrivals.

Use the notation $L_n f=\int f\,dL_n$. Let $Y_n,Y_n'$ be conditionally iid with law $L_n$ given the environment. Their respective pooled laws are

$$
\bar L_n=\mathbb E L_n=\mathcal L(Y_n),\qquad Q_n=\mathbb E(L_n\otimes L_n)=\mathcal L(Y_n,Y_n').
$$

This pair is not obtained by drawing one target from each of two independent runs. That experiment would give $\bar L_n\otimes\bar L_n$ by construction and would miss concentration failure. Repeated targets are allowed; their collision probability with fixed weights is $\sum_r w_{nr}^2$.

## 2. An exact two-target theorem

**Theorem 1 (weak concentration).** Let $L_n$ be random Borel probability measures on a Polish space and suppose $\bar L_n\Rightarrow\mu$, a deterministic probability measure. The following are equivalent:

1. $L_n\to\mu$ in probability in the weak topology.
2. $Q_n\Rightarrow\mu\otimes\mu$.
3. For every bounded Lipschitz real $f$, $\operatorname{Var}(L_n f)\to0$.
4. For every bounded continuous real $f$, $L_n f\to\mu f$ in $L^2$.

Item 2 alone in fact implies the assumed marginal convergence. If the state space is $\mathbb R$ and the limit CDF $F$ is continuous, the items are also equivalent to $\sup_t|F_n(t)-F(t)|\to0$ in probability. No independence across targets or across $n$ is needed.

**Proof.** Conditional sampling gives the identities

$$
\mathbb E[L_n f]=\bar L_n f,\qquad
\operatorname{Cov}(f(Y_n),g(Y_n'))=\operatorname{Cov}(L_n f,L_n g).
$$

Thus (2) implies (3) by applying weak convergence to the bounded continuous product test $f\otimes f$. Under (3), the marginal limit and Chebyshev give $L_n f\to\mu f$ in probability. Bounded Lipschitz integrals generate the weak topology on probability measures on a Polish metric space; controlling the finitely many tests in a basic neighborhood gives (1). The map $\nu\mapsto\nu\otimes\nu$ is weakly continuous. Under (1) its integrals against bounded continuous functions on the product converge in probability, and boundedness gives convergence of their expectations, proving (2). Under (1) the same argument applied to $|L_n f-\mu f|^2$ proves (4), which in particular implies (3). On $\mathbb R$, weak convergence to a continuous CDF implies uniform CDF convergence: choose a finite grid whose successive $F$-increments and tails are small, use convergence of the CDF at the grid points, and squeeze between grid points by monotonicity. This proof also works in probability. Conversely, uniform CDF convergence implies weak convergence. $\square$

For bounded continuous $H$ of any fixed number $k$ of times, Theorem 1 also gives

$$
\int H\,dL_n^{\otimes k}\ \,\longrightarrow\ \,\int H\,d\mu^{\otimes k}\quad\text{in }L^2.
$$

Indeed finite products and their bounded continuous integrals are weakly continuous. This includes nonlinear same-run observables such as bounded functions of a pair difference. Other continuous functionals of the realized measure converge in probability by the continuous mapping theorem. For example, quantiles converge where the limiting quantile is uniquely crossed (for quantile level $u$, $F(q-\epsilon)<u<F(q+\epsilon)$ for every $\epsilon>0$). A fixed-width centered window rate, $(F_n(t+h/2)-F_n(t-h/2))/h$, differs uniformly from its limiting counterpart by at most $2\|F_n-F\|_\infty/h$. This makes no claim at an arbitrarily finer resolution $h=h_n\downarrow0$ without a convergence rate. Nor does a two-target law generally identify the distribution of a *random* limiting profile: pair observations see only second-order information. For instance $L=(1-P)\delta_0+P\delta_1$ has the same pooled pair law whether $P=1/4,3/4$ equiprobably or $P=0,1/2,1$ with probabilities $1/8,3/4,1/8$, respectively.

### Moment upgrade and the role of uniform integrability

**Corollary 2 (mean Wasserstein convergence).** In the real-valued setup of Theorem 1, let $p\ge1$ and suppose each $\bar L_n$ has a finite $p$th moment. Then $\mu$ has finite $p$th moment and

$$
\mathbb E W_p^p(L_n,\mu)\longrightarrow0
$$

if and only if Theorem 1 holds and the pooled $p$th powers are uniformly integrable:

$$
\lim_{R\to\infty}\sup_n \int_{|x|>R}|x|^p\,\bar L_n(dx)=0.\tag{UI_p}
$$

Equivalently, one can assume $W_p(\bar L_n,\mu)\to0$ in place of weak marginal convergence plus (UI$_p$), and test the pair law for the rest. If only $W_p(L_n,\mu)\to0$ in probability is desired, (UI$_p$) is sufficient but is not necessary.

**Proof.** Write $C_R(x)=\max(-R,\min(x,R))$. Coupling a variable to its clipping incurs $p$th cost at most its $p$th tail moment. For fixed $R$, the clipped measures converge weakly in probability; on the compact interval $[-R,R]$, weak convergence implies $W_p$ convergence and $W_p^p\le(2R)^p$. The expected clipped cost tends to zero. Apply the triangle inequality to these three costs and let $R$ increase, using (UI$_p$) and the finite limit moment (by lower semicontinuity and bounded pooled moments). Conversely mean $W_p^p$ convergence gives weak convergence in probability. For any coupling of $x\sim L_n$ and $y\sim\mu$,

$$
|x|^p\mathbf 1_{|x|>R}\ \le\ 2^p\bigl(|x-y|^p+|y|^p\mathbf 1_{|y|>R/2}\bigr).
$$

Take the infimum over couplings and average to obtain (UI$_p$), using finite $p$th moments to handle finitely many initial indices. The same deterministic clipping and coupling argument with $\bar L_n$ gives the annealed reformulation. $\square$

In particular, at $p=2$, the run's mean $M_n=L_n\,\mathrm{id}$ satisfies

$$
\mathbb E|M_n-\mu\,\mathrm{id}|^2\le\mathbb E W_2^2(L_n,\mu),\qquad
\operatorname{Cov}(Y_n,Y_n')=\operatorname{Var}(M_n).
$$

More generally, $L_n f\to\mu f$ in probability and in $L^1$ for continuous $f$ with $|f(x)|\le C(1+|x|^p)$, by clipping the statistic and controlling its expectation outside the compact interval. If $|f(x)|^2\le C(1+|x|^p)$, the same approximation with Jensen gives $L^2$ convergence. The moment condition is not part of the weak criterion. For a finite-$p$th-moment limit, the exact upgrade from weak convergence in probability to $W_p$ convergence **in probability** is instead the weaker random-tail condition: for every $\nu>0$,

$$
\lim_{R\to\infty}\limsup_{n\to\infty}\Pr\left(\int_{|x|>R}|x|^p\,L_n(dx)>\nu\right)=0.
$$

Sufficiency follows from the same three-cost clipping proof in probability; necessity follows from the displayed coupling inequality before averaging it. The rare-common-delay example below separates this condition from (UI$_p$).

## 3. When one scalar covariance suffices

A pair $(U,V)$ is **positive quadrant dependent** (PQD) if

$$
\Pr(U>x,V>y)\ge\Pr(U>x)\Pr(V>y)\quad\text{for all }x,y\in\mathbb R.
$$

Equivalently, $\operatorname{Cov}(a(U),b(V))\ge0$ for bounded nondecreasing tests $a,b$ (integrate threshold indicators). The latter extends to square-integrable tests by truncation.

**Theorem 3 (scalar concentration under positive dependence).** Suppose $\bar L_n\Rightarrow\mu$ on $\mathbb R$ and the **pooled** same-run pair $(Y_n,Y_n')$ is PQD at each $n$. Then:

- Without any moment assumption, the conditions of Theorem 1 are equivalent to $\operatorname{Var}(L_n h)\to0$, where $h(x)=(2/\pi)\arctan x$ is one fixed bounded strictly increasing score.
- Under (UI$_2$), they are equivalent to $B_n=\operatorname{Var}(M_n)\to0$. This is also equivalent to convergence in mean squared $W_2$ cost.
- At each $n$ where the pooled second moment is finite, all Lipschitz test functions satisfy

$$
\big|\operatorname{Cov}(f(Y_n),g(Y_n'))\big|
\le \operatorname{Lip}(f)\operatorname{Lip}(g)\,B_n.\tag{1}
$$

**Proof.** For a PQD square-integrable pair $(U,V)$, first take 1-Lipschitz $f,g$. The four tests $u\mapsto u\pm f(u)$ and $v\mapsto v\pm g(v)$ are nondecreasing. Summing the association inequalities for equal signs gives $\operatorname{Cov}(U,V)+\operatorname{Cov}(f(U),g(V))\ge0$; summing for opposite signs gives $\operatorname{Cov}(U,V)-\operatorname{Cov}(f(U),g(V))\ge0$. Scale the tests to obtain (1); constant tests are trivial. For a single test, the opposite-sign covariance inequality is exactly variance polarization: $\operatorname{Cov}(L_n(L\,\mathrm{id}+f),L_n(L\,\mathrm{id}-f))=L^2B_n-\operatorname{Var}(L_n f)$ at $L=\operatorname{Lip}(f)$. The second equivalence follows by (1), Theorem 1 and Corollary 2. For the first, apply the same covariance bound to $(h(Y_n),h(Y_n'))$, a bounded PQD pair. Its covariance is $\operatorname{Var}(L_n h)$. For a bounded Lipschitz $f$, the function $z\mapsto f(C_R(h^{-1}(z)))$ extends by constants to a Lipschitz function on the real line for each fixed $R$, since the inverse is only used on $[h(-R),h(R)]$. Thus $\operatorname{Var}(L_n(f\circ C_R))\to0$ for fixed $R$ if $\operatorname{Var}(L_n h)\to0$. The squared difference between the clipped and unclipped statistics is at most $4\|f\|_\infty^2$ times $L_n(|x|>R)$ by Jensen. Its expectation is uniformly small as $R$ grows by annealed tightness. This proves sufficiency; necessity follows from bounded continuous testing. $\square$

**Where PQD holds.** For deterministic weights, pooled covariances are weighted averages of target-to-target covariances:

$$
\operatorname{Cov}(f(Y_n),g(Y_n'))
=\sum_{r,q}w_{nr}w_{nq}\operatorname{Cov}(f(X_{nr}),g(X_{nq})).\tag{2}
$$

If each target arrival is a coordinatewise nondecreasing function of independent environment coordinates, each summand is nonnegative for increasing $f,g$. To see this for a finite collection of coordinates, the one-coordinate inequality follows by taking an independent copy and expanding half the expected product of the two differences. Induct on the number of coordinates using total covariance; the conditional means remain nondecreasing in the conditioning coordinate by independence. Consequently a deterministic weighted mixture has pooled PQD. Independence is not essential to this implication: any associated environment vector (all coordinatewise nondecreasing real functions of the vector are nonnegatively correlated whenever bounded) also suffices. Target-level PQD is sufficient, not required: Theorem 3 is stated for the pooled pair itself. Random environment-dependent weights, signed routes, and random centering can violate PQD even when the original clock has it.

### Beyond exact PQD: a signed covariance diagnostic

There is an exact way to quantify cancellation. Write $Z_n=h(Y_n)$ and $Z_n'=h(Y_n')$ for the bounded score above; on $[-1,1]^2$ set

$$
K_n(u,v)=\operatorname{Cov}(\mathbf 1_{Z_n>u},\mathbf 1_{Z_n'>v}),\qquad
N_n=\int_{[-1,1]^2}(K_n)^-\,du\,dv.
$$

Here $a^-:=\max(0,-a)$. Without assuming PQD or moments, under the same weak annealed hypothesis the following additional criterion is exact:

$$
L_n\to\mu\text{ weakly in probability}
\quad\Longleftrightarrow\quad
\int_{[-1,1]^2}|K_n|\to0
\quad\Longleftrightarrow\quad
\operatorname{Var}(L_n h)\to0\ \text{and}\ N_n\to0.\tag{3}
$$

Indeed, writing $z=-1+\int_{-1}^1\mathbf 1_{z>u}\,du$ gives $\int K_n=\operatorname{Var}(L_n h)$, so $\int|K_n|=\operatorname{Var}(L_n h)+2N_n$. Theorem 1 gives $K_n(u,v)\to0$ at almost every threshold pair if concentration holds, since the limit score law has at most countably many atoms; dominated convergence applies. Conversely, for Lipschitz $a,b$ on $[-1,1]$, absolute continuity gives $a(z)=a(-1)+\int_{-1}^1 a'(u)\mathbf 1_{z>u}\,du$ and likewise for $b$. Their product covariance is bounded in absolute value by $\operatorname{Lip}(a)\operatorname{Lip}(b)\int|K_n|$ by Fubini. Taking the same clipped tests as in Theorem 3 and removing clipping by tightness yields Theorem 1. Exact PQD has $N_n=0$; absent PQD, the variance of a single score can hide cancellation between threshold covariances.

## 4. Mechanistic specializations

### Weighted additive routes

For each $n$, let $(\xi_{ni})_i$ be a finite family of independent centered real coordinates of variances $v_{ni}$, and write

$$
X_{nr}=b_{nr}+\sum_i a_{nri}\,\xi_{ni},\qquad
p_{ni}=\sum_r w_{nr}a_{nri}.
$$

Coefficients and offsets are deterministic and may vary across targets; coefficients are in normalized clock units. Coordinates may describe edges, gates, or shared cost drivers. For any real coefficients, independence gives the exact formulas

$$
\operatorname{Cov}(X_{nr},X_{nq})=\sum_i v_{ni}a_{nri}a_{nqi},\qquad
\operatorname{Var}(M_n)=A_n:=\sum_i v_{ni}p_{ni}^2.\tag{4}
$$

The covariance identities use only uncorrelated coordinates; independence is the condition here that also supplies positive dependence. In particular, if $a_{nri}\ge0$, the arrivals are nondecreasing in every coordinate, so Theorem 3 yields the following.

**Corollary 4 (weighted shared-route iff).** For independent additive nonnegative routes, assuming a weak annealed limit and (UI$_2$), $A_n\to0$ if and only if the realized profile converges weakly in probability to the annealed limit. If the limit CDF is continuous, this is also equivalent to uniform CDF convergence in probability. For every Lipschitz test one has the finite-size bound $\operatorname{Var}(L_n f)\le \operatorname{Lip}(f)^2 A_n$. No identical route laws, path-length equality, tree geometry, or Gaussianity are needed.

For ordinary fixed paths on a common deterministic clock of scale $s_n$, take $a_{nri}=\mathbf 1_{i\in r}/s_n$. Then

$$
A_n=\frac{1}{s_n^2}\sum_i v_{ni}\Pr_w(i\in r)^2
=\frac{1}{s_n^2}\,\mathbb E_{r,q\sim w\,\mathrm{iid}}\,\sum_{i\in r\cap q}v_{ni}.
$$

This is a *variance-weighted* overlap, not the raw number of common edges. It is a fraction of single-route variance when that variance is uniformly $s_n^2$ over routes; in general it is normalized by the chosen common scale. Fractional or repeated edge usage is covered by nonnegative coefficients. A large shared edge can be negligible if its variance is small; many shared edges can matter in aggregate.

**Tree CLT as consequence.** In a depth-$n$ equal-depth cohort with independent edges and identical laws within each level, let $s_n^2$ sum the level variances, and center by the sum of their means. Each target then has the same marginal law and its standardized second moment is exactly 1. The one-path Lindeberg condition gives $\bar L_n\Rightarrow N(0,1)$; convergence of the second moments to the Gaussian second moment gives (UI$_2$). For the latter, bounded truncated squares converge in expectation, so $\limsup_n\mathbb E[(Y_n^2-R^2)_+]=\mathbb E[(G^2-R^2)_+]$, where $G\sim N(0,1)$; use $Y_n^2\mathbf 1_{|Y_n|>\sqrt2R}\le2(Y_n^2-R^2)_+$ and handle the finitely many initial indices. Corollary 4 now gives the iff on that common clock. The Gaussian step and the overlap step are logically distinct.

**Signed coefficients.** Signed covariance overlap $A_n\to0$ is still necessary under (UI$_2$), but it is not sufficient. A valid sufficient condition is $A_n^{\mathrm{abs}}\to0$, where

$$
A_n^{\mathrm{abs}}:=\sum_i v_{ni}\left(\sum_r w_{nr}|a_{nri}|\right)^2.
$$

Indeed resampling coordinate $i$ changes $L_n f$ by at most $\operatorname{Lip}(f)|\xi_{ni}-\xi_{ni}'|\sum_r w_{nr}|a_{nri}|$. Efron–Stein gives $\operatorname{Var}(L_n f)\le\operatorname{Lip}(f)^2 A_n^{\mathrm{abs}}$, and Theorem 1 applies. The absolute-overlap condition is not necessary. If for each coordinate all nonzero route coefficients have the same sign, orient that coordinate to make them nonnegative and recover the iff; a uniform comparison $A_n^{\mathrm{abs}}\le C A_n$ is another sufficient structural hypothesis for the iff. The counterexamples below show why neither replacement can be asserted unconditionally.

### Nonlinear monotone arrivals, including fastest-route search

Take independent coordinates and $X_{nr}=G_{nr}(\xi_n)$ for deterministic coordinatewise nondecreasing functions. This includes the minimum of finitely many nonnegative-coefficient route costs, a maximum of prerequisite times, or compositions of nondecreasing operations. On the unshifted common clock, Theorem 3 still gives an iff in terms of the **actual** pair covariance, or the bounded score without moment assumptions. Fixed weighted route intersection no longer computes it: the fastest route can change with the environment. A genuinely adaptive search policy also need not have any such monotonicity.

For square-integrable arrivals, there is an exact effective overlap even when the costs are nonlinear. Suppress $n$, fix any order of independent coordinates, and set $\mathcal F_i=\sigma(\xi_1,\ldots,\xi_i)$ and $D_iX_r=\mathbb E[X_r\mid\mathcal F_i]-\mathbb E[X_r\mid\mathcal F_{i-1}]$. Orthogonality of martingale differences gives

$$
B=\sum_i\mathbb E\left(\sum_r w_r D_iX_r\right)^2,
\qquad
\operatorname{Cov}(X_r,X_q)=\sum_i\mathbb E[D_iX_r D_iX_q].\tag{5}
$$

In the monotone case the conditional expectations as functions of $\xi_i$, with earlier coordinates fixed, are both nondecreasing; independence and the one-coordinate covariance inequality show that each term in the target-pair sum is nonnegative. The allocation across coordinates may depend on the reveal order, but its sum does not. This expression is a covariance identity, not a claim that literal intersections of selected paths suffice.

There is also a sufficient resampling test for general nonlinear arrivals. If $X_r^{(i)}$ denotes the outcome with coordinate $i$ independently resampled, Efron–Stein yields

$$
\operatorname{Var}(L f)\le\frac{\operatorname{Lip}(f)^2}{2}
\sum_i \mathbb E\left(\sum_r w_r|X_r-X_r^{(i)}|\right)^2.
$$

For fastest-route costs, if the $i$th coordinate increases by $\Delta\ge0$, the cost increase lies between $0$ and $\Delta$ times the coefficient of $i$ on a minimizing route at the lower-coordinate environment: evaluate that same route at the higher coordinate. This bounds the resampling test by actual lower-environment route usage, not by overlap of arbitrary nominal paths. The bound is sufficient, not an iff. For example, if every target equals the Boolean AND of $n$ independent Bernoulli$(1/2)$ coordinates multiplied by $2^{n/2}/\sqrt n$, its variance tends to zero while the displayed sum with the factor $1/2$ (and unit Lipschitz factor) stays $1/2$. The annealed squared variables in this example are uniformly integrable since their expectations tend to zero. The two-target theorem remains exact even if monotonicity or independence fails.

## 5. Falsification: what the annealed curve leaves out

### Identical pooled binomial laws, different aligned profiles

Let $n$ be divisible by 4. Each edge independently costs either 1 or 2 rounds with probability $1/2$, and all leaves have equal target weights. Compare two depth-$n$ trees:

- **A:** one shared $n/4$-edge stem, then a full binary tree of depth $3n/4$;
- **B:** two disjoint $n/2$-edge stems starting at the root, each followed by a full binary tree of depth $n/2$ and carrying half the target mass.

Every target time is distributed as $n+\mathrm{Binomial}(n,1/2)$ in both trees, exactly at every $n$. On the deterministic clock with center $3n/2$ and scale $\sqrt n/2$, let $R_n$ be the fraction of shared edges for a pair of leaves. Extra shared depth in a full binary tree has tail at most $2^{-k}$ at depth $k$. Thus $R_n\to1/4$ in probability in A; in B, $R_n\Rightarrow \frac12\delta_0+\frac12\delta_{1/2}$ because the two targets choose their stems independently. In both, $\mathbb E R_n\to1/4$, but the means are not asserted identical at finite depth. A common launch-clock profile does not concentrate in either topology: $A_n=\mathbb E R_n$. Mean overlap is sufficient to diagnose concentration within Corollary 4, not to identify a nonconcentrating shape.

In A, subtract the realized stem delay and use the proper internal centering and scale: the remaining tree satisfies the concentration CLT because its expected overlap depth is bounded while its total depth diverges. In B, after deterministic launch centering/scaling, the random probability measure converges **in distribution** to the mixture

$$
\tfrac12 N(S_1,1/2)+\tfrac12 N(S_2,1/2),\qquad S_1,S_2\ \text{iid}\ N(0,1/2).
$$

In each subtree the relative profile concentrates by the same binary-tree argument, while its stem contributes an independent centered shift with the stated CLT. Translation by the realized shifts preserves the bounded Lipschitz distance between the internal profile and its translated Gaussian, and the Gaussian mixture depends continuously on the shifts, which proves the claim. Starting one clock after either stem does not remove the difference between shifts; aligning the two components **separately** is a different operation. For a realized limiting mixture with half-separation $d=|S_1-S_2|/2$, its fourth cumulant is $-2d^4$: after subtracting the mixture mean it is an independent Gaussian plus an equiprobable sign times $d$. This is nonzero almost surely and cannot be removed by a nondegenerate affine rescaling. A non-Gaussian mixture need not be bimodal.

A clock-shift invariant observable is the difference $D_n=Y_n-Y_n'$ between same-run normalized times, pooled across runs. Shared edges cancel. Given $R_n$, $D_n$ is a sum of $2n(1-R_n)$ independent equiprobable signs divided by $\sqrt n$. Its second and fourth conditional moments are $2(1-R_n)$ and $12(1-R_n)^2-4(1-R_n)/n$, by expansion of an independent sign sum. Consequently, when the variance is nonzero,

$$
\operatorname{ExcessKurtosis}(D_n)
=\frac{3\operatorname{Var}(R_n)}{(1-\mathbb E R_n)^2}
 - \frac{1}{n(1-\mathbb E R_n)}.
$$

The limits are 0 in A and $1/3$ in B. This statistic is the kurtosis of **pooled same-run differences**, not of a single run's profile. It is invariant to shifting all times in each run, not to arbitrary random rescaling.

### Other hypotheses that cannot be dropped

| Proposed shortcut | Counterexample |
| --- | --- |
| Weak annealed convergence alone suffices. | Let every target in the run have the identical $N(0,1)$ arrival $G_n$. Then $\bar L_n=N(0,1)$ but $L_n=\delta_{G_n}$ in every run and $Q_n$ is supported on the diagonal. |
| Zero shared centroid variance is enough without PQD. | Give two routes equal weights and signed coefficients $+1,-1$ on the same centered coordinate $\xi$, uniform on $\{-2,-1,1,2\}$. Then $L_n=\tfrac12(\delta_{-\lvert\xi\rvert}+\delta_{\lvert\xi\rvert})$, the centroid and odd-score means are identically zero, and the profile remains random. All moments are bounded. |
| Vanishing absolute overlap is necessary for signed routes. | Use the same signed routes but take $\xi$ an equiprobable sign. The profile is deterministic, whereas $A_n^{\mathrm{abs}}=1$. |
| Weak concentration implies vanishing centroid variance without (UI$_2$). | Put every target at $n$ with probability $n^{-2}$, and at 0 otherwise. This pooled pair is PQD and $L_n\to\delta_0$ weakly (even in $W_2$ in probability), but $\operatorname{Var}(M_n)=1-n^{-2}$ and $\mathbb E W_2^2(L_n,\delta_0)=1$. |
| Weak convergence is uniform CDF convergence even at atoms. | The deterministic $L_n=\delta_{1/n}$ converges weakly to $\delta_0$ but has CDF error 1 at time 0. |
| Overlap of nominated routes computes covariance for fastest-route arrival. | Every target has a nominated common trunk whose delay lies in $[2,3]$, and a private deterministic route of length 1. The nominated overlap stays positive but every actual earliest arrival is 1. |

## 6. Which generalization answers which question?

| Criterion | Assumptions beyond weak annealed convergence | What it answers |
| --- | --- | --- |
| Same-run pair law factors | None | Exact for weak concentration, even with adaptive paths, environment-dependent target weights, and common random clocks. It does not compute the marginal limit. |
| Variance of one bounded increasing score vanishes | Pooled pair PQD (or vanishing negative threshold mass in (3)) | Exact for weak concentration without tail assumptions. The score is not raw-time variance. |
| Raw-time centroid variance vanishes | Pooled pair PQD and (UI$_2$) | Exact for weak concentration and mean squared $W_2$ convergence. For monotone fastest-route costs it measures actual arrival dependence, not nominal-path overlap. |
| Independent additive nonnegative overlap vanishes | (UI$_2$), deterministic weights and coefficients, nonnegative route costs per coordinate | Exact, with a route-incidence formula. Gaussian shape still needs a separate one-target theorem. |
| Absolute sensitivity/resampling quantity vanishes | Independent coordinates and controlled tested sensitivities | Sufficient for weak concentration, not generally necessary. Useful when cancellation or route changes rule out a fixed-path formula. |

These are statements about **coverage**, the cumulative mass of a predefined target cohort reached by a specified search and clock. Adoption is a different observable: users, firms, or markets may adopt previously discovered designs at heterogeneous times, choose among substitutes, and respond to prices or networks. Commercial performance, the best design found so far, and growth of the feasible cohort are likewise distinct. None of the results identifies those processes. Nor does a theorem about a sequence of normalized cohorts show recurrence across scales within one realization: a fractal or hierarchical universality claim would need explicit cross-scale structure and tests. The binary-tree examples are controlled mechanisms, not evidence about real R&D.

The proofs use standard probabilistic ingredients: weak convergence of product measures, the one-coordinate covariance inequality and its independent-coordinate extension (Harris association), moment uniform integrability, and Efron–Stein. Gaussian branching profiles are an established subject; see [Biggins (1990)](https://doi.org/10.1016/0304-4149(90)90018-N) and [Grübel and Kabluchko](https://arxiv.org/abs/1503.04616). For random tree-delay limiting measures with geometric scales, see [Benjamini, Gurel-Gurevich, and Solomyak](https://arxiv.org/abs/math/0608271). This note isolates the diagnostic and its limitations; it asserts neither priority for those ingredients nor a general CLT for fastest-route minima. The mathematical statements above are informal proofs; the machine-checked scope is described separately in the formalization documentation.
