# Normalized limits of the defects

For k ≥ 1 let Δ_k(m) = Tr H^k − Tr H_C^k on the level-m gasket graph, and let N_m = 3^(m+1) + 3 be the dimension of the Hilbert space. Put

```math
I_k(\theta)=\lim_{m\to\infty}\frac{\Delta_k(m)}{N_m},\qquad s=\sin\frac{\theta}{2},\quad c=\cos\frac{\theta}{2}.
```

## 1. From a recurrence to a limit

**Lemma 1 (elementary).** If Δ_k(m + 1) = 3 Δ_k(m) + C_k for all m ≥ m₀, then Δ_k(m) = A·3^m − C_k/2 with A = (Δ_k(m₀) + C_k/2)/3^(m₀), and

```math
I_k(\theta)=\frac{\Delta_k(m_0)+C_k/2}{3^{m_0+1}} .
```

*Proof.* Induction gives Δ_k(m) + C_k/2 = 3^(m−m₀)(Δ_k(m₀) + C_k/2). Divide by 3^(m+1) + 3 and let m grow. ∎

The recurrence is proved for every k from the level m₁(k) = min{m : 2^m > 2⌊k/2⌋} in [LEVEL_RECURRENCE.md](LEVEL_RECURRENCE.md), Theorem 4; in particular every I_k exists. Numerically (`computational/check_level_recurrence.py`) it holds earlier: for k = 4, 5 from m₀ = 1 and for k = 6, 7, 8 from m₀ = 2, with agreement to rounding error (θ = 0.7 and 2.0, levels up to 5). For k = 4, 6, 8 the recurrences are also theorems or certified results of Evgeny-Theorem, within the ranges stated there.

## 2. Closed forms

Applying Lemma 1, fitting the angular dependence and reconstructing the rational coefficients gives

```math
\begin{aligned}
I_4&=-\tfrac{16}{9}\,s^2,\\
I_5&=-\tfrac{20}{9}\,s^2\,(16-c),\\
I_6&=-\tfrac{16}{9}\,s^2\,(257-30c),\\
I_7&=\tfrac{1}{27}\,s^2\,\bigl(-130368+22260\,c+56\,s\bigr),\\
I_8&=\tfrac{1}{27}\,s^2\,\bigl(-1236736+282240\,c-2016\,c^2+s\,(1792-192\,c)\bigr).
\end{aligned}
```

At θ = π (c = 0, s = 1) these are −16/9, −320/9, −4112/9, −130312/27 and −1234944/27, that is about −1.78, −35.56, −456.89, −4826.37 and −45738.67.

**Status of each line.**

| k | Status |
|---|---|
| 4 | Imported theorem (Lean-checked upstream). The fit reproduces it to 10⁻¹³. |
| 6, 8 | The recurrence is an upstream result; the closed form is reconstructed numerically and agrees with the upstream value at θ = π. |
| 5, 7 | The recurrence is proved (LEVEL_RECURRENCE.md); the closed forms are numerical. |

The closed forms for k = 5, …, 8 were reconstructed from numerical fits and then compared, by `computational/check_limit_formulas.py`, with the limits implied by the recurrence at four angles not used for the fit (agreement to 10⁻⁷ relative). This is evidence, not a proof.

## 3. A term odd in sin(θ/2)

The terms for k = 7 and 8 contain a part that is odd in s = sin(θ/2): 56 s³/27 in I_7 and s³(1792 − 192c)/27 in I_8. It is absent for k ≤ 6. Under θ → −θ it changes sign, so the effective action is not symmetric under reversal of the flux.

A possible origin, not verified here: for U_n = c·I − i s (n·σ), tr(U_x U_y U_z) = 2c³ − 2s³, whereas the reversed order gives 2c³ + 2s³. A cycle that carries rotations about three different axes in the cyclic order x, y, z of the connection is not equivalent to its mirror image. The first such cycles may appear at length 7, which would explain why the term starts at k = 7. This remains to be checked.

## 4. The effective action per degree of freedom

For μ above the norm bound, the series of Proposition 4.1 converges uniformly in m, because |Δ_k| ≤ 2·8^k·N_m, so after division by N_m the terms are bounded by 2(8/μ)^k/k. Hence the limit may be taken termwise:

```math
\lim_{m\to\infty}\frac{\Gamma_m-\Gamma_m^{\mathrm C}}{N_m}
=\sum_{k\ge4}\frac{(-1)^{k+1}}{k\,\mu^{k}}\,I_k(\theta),
```

provided each I_k exists. With the closed forms above, the first five terms (k = 4, …, 8) are known, in the sense of the status table. All higher terms are open.

## 5. What would prove this

1. A proof of the sharp starting levels m₀(k) (the recurrence itself is proved from m₁(k), LEVEL_RECURRENCE.md).
2. A proof of the closed forms, for example from an exact count of cycles by length, flux-edge content and axis sequence.
3. The general structure of I_k for k ≥ 9, including the order in which new angular terms appear.
