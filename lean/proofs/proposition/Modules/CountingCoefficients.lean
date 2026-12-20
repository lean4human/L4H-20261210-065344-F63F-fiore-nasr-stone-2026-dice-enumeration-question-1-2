import Mathlib

open scoped BigOperators

namespace SameSizeDiceEnumeration

variable {ι σ : Type*}

lemma product_of_monomials (s : Finset ι) (v : ι → σ →₀ ℕ) :
    (∏ i ∈ s, MvPolynomial.monomial (v i) (1 : ℕ)) =
      MvPolynomial.monomial (∑ i ∈ s, v i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.monomial_mul_monomial, one_mul]

lemma monomial_power (v : σ →₀ ℕ) (k : ℕ) :
    (MvPolynomial.monomial v (1 : ℕ))^k = MvPolynomial.monomial (k • v) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, MvPolynomial.monomial_mul_monomial, add_nsmul]
      simp

/-- Each row selects a multiplicity independently. One coefficient counts
the selections having the specified aggregate exponent. -/
theorem coefficient_counts_choices [Fintype ι] (n : ℕ) (v : ι → σ →₀ ℕ) (t : σ →₀ ℕ) :
    (show MvPolynomial σ ℕ from
      ∏ i : ι, ∑ k : Fin (n+1), (MvPolynomial.monomial (v i) (1 : ℕ))^k.val).coeff t =
        Nat.card {f : ι → Fin (n+1) // ∑ i : ι, (f i).val • v i = t} := by
  classical
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  simp_rw [monomial_power, product_of_monomials, MvPolynomial.coeff_monomial]
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]


end SameSizeDiceEnumeration
