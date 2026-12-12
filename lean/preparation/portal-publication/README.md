# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting same-size dice relabelings in Fiore–Nasr–Stone Question 1.2

## Original statement

    For positive integers $n,m$, start with $n$ standard $m$-sided dice, each with labels $1,\ldots,m$. How many relabelings of these $n$ dice preserve the number of face choices giving each sum? Labels are positive integers and may repeat. Count each multiset of dice once, with each die specified by the multiplicity of each label.
    
    Equivalently, let $C(n,m)$ count multisets $\{P_1,\ldots,P_n\}$ of polynomials in $\mathbb{Z}_{\ge 0}[x]$ with $P_i(0)=0$, $P_i(1)=m$ for every $i$, and
    $$
    \prod_{i=1}^n P_i(x)=(x+x^2+\cdots+x^m)^n.
    $$
    The Lean target asks for the following exact count using the cyclotomic factorization in §3. Put $D_m=\{d>1:d\mid m\}$ and let $\Phi_d$ denote the $d$th cyclotomic polynomial. For each $a\colon D_m\to\{0,\ldots,n\}$, define $P_a(x)=x\prod_{d\in D_m}\Phi_d(x)^{a(d)}$. Let $A_{n,m}$ consist of the vectors $a$ for which $P_a$ has nonnegative coefficients and $P_a(1)=m$. Set $W_a=y\prod_{d\in D_m} z_d^{a(d)}$ in commuting indeterminates $y$ and $z_d$. Establish the coefficient formula
    $$
    C(n,m)=\left[y^n\prod_{d\in D_m}z_d^n\right]
      \prod_{a\in A_{n,m}}\left(\sum_{k=0}^n W_a^k\right).
    $$
    The bracket extracts the coefficient of the indicated monomial.

## Source or original work

    Evelyn Fiore, George D. Nasr, and Cooper Stone, Dice Relabeling Using Square-Sided Dice, arXiv:2606.20311v1 (18 June 2026). Question 1.2, p. 1, and its generating-function reformulation in §3, p. 4. The cyclotomic identities used in the target are in §3, p. 5.

## Definitions and assumptions

    The integers $n,m$ are positive. All dice have $m$ faces with positive integer labels, and repeated labels are allowed. A relabeling is an unordered multiset of dice, with each die specified by its face-label multiplicities. These conventions follow the count of two in Question 1.1 and the factor $x$ on each die in §§4–6.

## Source attribution

Authors: Evelyn Fiore, George D. Nasr, Cooper Stone

Location: Question 1.2, p. 1, and its generating-function reformulation in §3, p. 4. The cyclotomic identities used in the target are in §3, p. 5.

Fiore, Nasr, and Stone state Question 1.2 in this form and credit earlier work to J. A. Gallian and D. J. Rusin. Their discussion on p. 1 cites Gallian–Rusin, Theorem 2, for the three possible individual dice when $m$ is a product of two primes, allowing equality, and reports results for prime powers. The multivariate coefficient expression is the formulation of the Lean target based on §3.

Previous manuscript commit: `9682b223ef840b8750a4ac7cdfd20b655da49674`

## 中文题面

设 $n,m$ 为正整数。有 $n$ 枚标准的 $m$ 面骰子，每枚骰子的各面依次标为 $1,\ldots,m$。有多少种重标记方式，使每个点数和对应的掷骰结果数都保持不变？标签为正整数，可以重复。每枚骰子由各标签的出现次数确定，每个骰子多重集只计一次。

等价地，令 $C(n,m)$ 为满足下列条件的多项式多重集 $\{P_1,\ldots,P_n\}$ 的数目。各 $P_i$ 属于 $\mathbb{Z}_{\ge 0}[x]$，且 $P_i(0)=0$、$P_i(1)=m$，并且
$$
\prod_{i=1}^n P_i(x)=(x+x^2+\cdots+x^m)^n.
$$
Lean 目标依据第 3 节的分圆因式分解，要求给出如下精确计数。令 $D_m=\{d>1:d\mid m\}$，以 $\Phi_d$ 表示第 $d$ 个分圆多项式。对每个 $a\colon D_m\to\{0,\ldots,n\}$，定义 $P_a(x)=x\prod_{d\in D_m}\Phi_d(x)^{a(d)}$。令 $A_{n,m}$ 为所有使 $P_a$ 的系数非负且 $P_a(1)=m$ 的向量 $a$ 所成的集合。取可交换的不定元 $y$ 与 $z_d$，记 $W_a=y\prod_{d\in D_m} z_d^{a(d)}$。证明系数公式
$$
C(n,m)=\left[y^n\prod_{d\in D_m}z_d^n\right]
  \prod_{a\in A_{n,m}}\left(\sum_{k=0}^n W_a^k\right).
$$
方括号表示提取指定单项式的系数。
