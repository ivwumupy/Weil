# Weil II on the affine line

We formalize Theorem 1.1 of Dingxin Zhang's *On an elementary proof of Weil II*, [arXiv:2611.30749v1](https://arxiv.org/abs/2611.30749v1).

Let $\mathcal F$ be a lisse $\overline{\mathbb Q}_\ell$-sheaf on $\mathbb A^1_{\mathbb F_q}$, where $\ell$ is a prime with $\ell\nmid q$. Fix an embedding $\iota:\overline{\mathbb Q}_\ell\hookrightarrow\mathbb C$ and a real number $w$. Suppose that for every $m\ge 1$ and every $x\in\mathbb A^1(\mathbb F_{q^m})$, each geometric Frobenius eigenvalue $\gamma$ on the stalk at $x$ satisfies $|\iota(\gamma)|\le q^{mw/2}$.

Then every geometric Frobenius eigenvalue $\alpha$ on the compactly supported cohomology group $H_c^1(\mathbb A^1_{\overline{\mathbb F}_q},\mathcal F)$ satisfies

$$
|\iota(\alpha)| \le q^{(w+1)/2}.
$$

The Lean declaration is `ZhangWeilII.weil_II_affineLine_qbar`. [MainTheorem.lean](ZhangWeilII/MainTheorem.lean)
