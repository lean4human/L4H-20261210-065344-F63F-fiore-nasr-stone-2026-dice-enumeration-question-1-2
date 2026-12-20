import CountingCoefficients
import DiceFactors

open scoped BigOperators Polynomial
open Polynomial UniqueFactorizationMonoid

namespace SameSizeDiceEnumeration

noncomputable def candidateSet (n m : ℕ) : Finset (Divisor m → Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun a => isDie m (factorPolynomial a))

abbrev Candidate (n m : ℕ) := ↥(candidateSet n m)

def rowExponent {n m : ℕ} (a : Divisor m → Fin (n+1)) : Option (Divisor m) → ℕ
  | none => 1
  | some d => (a d).val

noncomputable def rowWeight {n m : ℕ} (a : Divisor m → Fin (n+1)) :
    Option (Divisor m) →₀ ℕ :=
  Finsupp.single none 1 + ∑ d : Divisor m, Finsupp.single (some d) (a d).val

noncomputable def targetWeight (n m : ℕ) : Option (Divisor m) →₀ ℕ :=
  Finsupp.single none n + ∑ d : Divisor m, Finsupp.single (some d) n

lemma rowWeight_apply {n m : ℕ} (a : Divisor m → Fin (n+1)) (i : Option (Divisor m)) :
    rowWeight a i = rowExponent a i := by
  classical
  cases i <;> simp [rowWeight, rowExponent, Finsupp.single_apply]

lemma targetWeight_apply (n m : ℕ) (i : Option (Divisor m)) : targetWeight n m i = n := by
  classical
  cases i <;> simp [targetWeight, Finsupp.single_apply]

lemma rowMonomial {n m : ℕ} (a : Divisor m → Fin (n+1)) :
    MvPolynomial.X none * (∏ d : Divisor m, MvPolynomial.X (some d) ^ (a d).val) =
      MvPolynomial.monomial (rowWeight a) (1 : ℕ) := by
  classical
  simp only [MvPolynomial.X, monomial_power, Finsupp.smul_single, nsmul_one, product_of_monomials,
    MvPolynomial.monomial_mul_monomial, one_mul, rowWeight]
  rfl

def Selection (n m : ℕ) := {f : Candidate n m → Fin (n+1) //
  ∀ i : Option (Divisor m), (∑ a : Candidate n m, (f a).val * rowExponent a.val i) = n}

theorem coefficientCount_eq_selections (n m : ℕ) :
    coefficientCount n m = Nat.card (Selection n m) := by
  classical
  unfold coefficientCount
  change (show MvPolynomial (Option (Divisor m)) ℕ from
    ∏ a ∈ candidateSet n m, ∑ k ∈ Finset.range (n+1),
      (MvPolynomial.X none * ∏ d : Divisor m, MvPolynomial.X (some d) ^ (a d).val)^k).coeff
      (targetWeight n m) = _
  simp_rw [rowMonomial, ← Fin.sum_univ_eq_sum_range]
  rw [← Finset.prod_coe_sort, coefficient_counts_choices]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  change ((∑ a : Candidate n m, (f a).val • rowWeight a.val) = targetWeight n m) ↔
    ∀ i : Option (Divisor m), (∑ a : Candidate n m, (f a).val * rowExponent a.val i) = n
  rw [Finsupp.ext_iff]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, nsmul_eq_mul,
    rowWeight_apply, targetWeight_apply]
  rfl


noncomputable def candidatePolynomial {n m : ℕ} (a : Candidate n m) : ℤ[X] :=
  factorPolynomial a.val

lemma candidatePolynomial_injective (n m : ℕ) : Function.Injective (@candidatePolynomial n m) :=
  fun _ _ h => Subtype.ext (factorPolynomial_injective m n h)

lemma candidate_isDie {n m : ℕ} (a : Candidate n m) : isDie m (candidatePolynomial a) := by
  classical
  have h := a.property
  unfold candidateSet at h
  exact (Finset.mem_filter.mp h).2

lemma expanded_card {ι α : Type*} [Fintype ι] (f : ι → α) (k : ι → ℕ) :
    (expanded f k).card = ∑ i : ι, k i := by
  classical
  unfold expanded
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => simp [Finset.sum_insert h, ih]

lemma expanded_map_sum {ι α : Type*} [Fintype ι] (f : ι → α) (k : ι → ℕ) (g : α → ℕ) :
    ((expanded f k).map g).sum = ∑ i : ι, k i * g (f i) := by
  classical
  unfold expanded
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
      simp [Finset.sum_insert h, Multiset.map_replicate, Multiset.sum_replicate, ih]

lemma factorPolynomial_factor_count {n m : ℕ} (a : Divisor m → Fin (n+1))
    (i : Option (Divisor m)) :
    (normalizedFactors (factorPolynomial a)).count (basicFactor i) = rowExponent a i := by
  classical
  rw [factorPolynomial_eq_basicProduct, basicProduct_normalizedFactors,
    expanded_count (basicFactor_injective m)]
  cases i <;> rfl

noncomputable def realization {n m : ℕ} (hm : 0 < m) (s : Selection n m) :
    {dice : Multiset ℤ[X] // isRelabeling n m dice} := by
  classical
  let k (a : Candidate n m) := (s.val a).val
  refine ⟨expanded candidatePolynomial k, ?_, ?_, ?_⟩
  · rw [expanded_card]
    simpa [k, rowExponent] using s.property none
  · intro p hp
    obtain ⟨a, rfl⟩ := expanded_mem_range hp
    exact candidate_isDie a
  · rw [expanded_prod, standard_eq_basicProduct hm, ← Finset.prod_pow]
    simp_rw [candidatePolynomial, factorPolynomial_eq_basicProduct, ← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simp_rw [mul_comm]
    exact s.property i

lemma realization_injective {n m : ℕ} (hm : 0 < m) :
    Function.Injective (@realization n m hm) := by
  classical
  intro s t h
  apply Subtype.ext
  funext a
  apply Fin.ext
  have e := congrArg (fun q => q.val.count (candidatePolynomial a)) h
  change (expanded candidatePolynomial (fun i => (s.val i).val)).count (candidatePolynomial a) =
    (expanded candidatePolynomial (fun i => (t.val i).val)).count (candidatePolynomial a) at e
  simpa only [expanded_count (candidatePolynomial_injective n m)] using e

lemma realization_surjective {n m : ℕ} (hm : 0 < m) :
    Function.Surjective (@realization n m hm) := by
  classical
  rintro ⟨dice, hd⟩
  let k (a : Candidate n m) : Fin (n + 1) :=
    ⟨dice.count (candidatePolynomial a), Nat.lt_succ_of_le
      ((Multiset.count_le_card ..).trans_eq hd.1)⟩
  have supports (p : ℤ[X]) (hp : p ∈ dice) :
      p ∈ Set.range (@candidatePolynomial n m) := by
    obtain ⟨a, hDie, heq⟩ := factorPolynomial_covers_relabeling hm hd hp
    exact ⟨⟨a, by simpa [candidateSet] using hDie⟩, heq⟩
  have reconstruct : expanded candidatePolynomial (fun a => (k a).val) = dice :=
    expanded_reconstruct (candidatePolynomial_injective n m) dice supports
  have balances (i : Option (Divisor m)) :
      (∑ a : Candidate n m, (k a).val * rowExponent a.val i) = n := by
    have hcount := relabeling_factor_count hm hd i
    rw [← reconstruct, expanded_map_sum] at hcount
    simpa [candidatePolynomial, factorPolynomial_factor_count] using hcount
  refine ⟨⟨k, balances⟩, Subtype.ext ?_⟩
  exact reconstruct

theorem same_size_dice_count : wishpool_target_prop := by
  intro n m hn hm
  rw [coefficientCount_eq_selections]
  exact Nat.card_congr (Equiv.ofBijective (realization hm)
    ⟨realization_injective hm, realization_surjective hm⟩).symm


end SameSizeDiceEnumeration
