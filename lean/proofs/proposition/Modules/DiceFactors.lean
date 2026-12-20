import Target

open scoped BigOperators Polynomial
open Polynomial UniqueFactorizationMonoid

namespace SameSizeDiceEnumeration

noncomputable def basicFactor {m : ℕ} : Option (Divisor m) → ℤ[X]
  | none => X
  | some d => cyclotomic d.val ℤ

lemma divisor_gt_one {m : ℕ} (d : Divisor m) : 1 < d.val := by
  obtain ⟨hne, hd⟩ := Finset.mem_erase.mp d.property
  have hp := Nat.pos_of_mem_divisors hd
  omega

lemma basicFactor_monic {m : ℕ} (i : Option (Divisor m)) : (basicFactor i).Monic := by
  cases i with
  | none => exact monic_X
  | some d => exact cyclotomic.monic _ _

lemma basicFactor_irreducible {m : ℕ} (i : Option (Divisor m)) :
    Irreducible (basicFactor i) := by
  cases i with
  | none => exact irreducible_X
  | some d => exact cyclotomic.irreducible (zero_lt_one.trans (divisor_gt_one d))

lemma basicFactor_injective (m : ℕ) : Function.Injective (@basicFactor m) := by
  intro i j eq
  cases i <;> cases j
  · rfl
  · rename_i d
    have different := congrArg (fun p : ℤ[X] => p.coeff 0) eq
    simp [basicFactor, cyclotomic_coeff_zero ℤ (divisor_gt_one d)] at different
  · rename_i d
    have different := congrArg (fun p : ℤ[X] => p.coeff 0) eq
    simp [basicFactor, cyclotomic_coeff_zero ℤ (divisor_gt_one d)] at different
  · exact congrArg some (Subtype.ext (cyclotomic_injective eq))

lemma standard_eq_basicProduct {m : ℕ} (hm : 0 < m) :
    standard m = ∏ i : Option (Divisor m), basicFactor i := by
  classical
  rw [Fintype.prod_option]
  change (∑ i ∈ Finset.range m, X^(i+1) : ℤ[X]) =
    X * ∏ d : Divisor m, cyclotomic d.val ℤ
  rw [Finset.prod_coe_sort (m.divisors.erase 1) (fun d => cyclotomic d ℤ)]
  rw [prod_cyclotomic_eq_geom_sum hm ℤ, Finset.mul_sum]
  simp only [pow_succ']

lemma standard_monic {m : ℕ} (hm : 0 < m) : (standard m).Monic := by
  rw [standard_eq_basicProduct hm]
  exact monic_prod_of_monic _ _ fun i _ => basicFactor_monic i

lemma die_nonzero {m : ℕ} (hm : 0 < m) {p : ℤ[X]} (hp : isDie m p) : p ≠ 0 := by
  intro h
  have heval := hp.2.1
  rw [h, eval_zero] at heval
  exact (Nat.cast_ne_zero.mpr hm.ne' heval.symm)

lemma leading_coefficient_positive {m : ℕ} (hm : 0 < m) {p : ℤ[X]}
    (hp : isDie m p) : 0 < p.leadingCoeff := by
  have h := hp.2.2 ⟨p.natDegree, Nat.lt_succ_self _⟩
  change 0 ≤ p.leadingCoeff at h
  exact lt_of_le_of_ne h (leadingCoeff_ne_zero.mpr (die_nonzero hm hp)).symm

lemma relabeling_monic {n m : ℕ} (hm : 0 < m) {dice : Multiset ℤ[X]}
    (h : isRelabeling n m dice) : ∀ p ∈ dice, p.Monic := by
  intro p hp
  obtain ⟨others, hsplit⟩ := Multiset.exists_cons_of_mem hp
  have prodPositive (s : Multiset ℤ[X]) (hs : ∀ q ∈ s, 0 < q.leadingCoeff) :
      0 < s.prod.leadingCoeff := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons q rest ih =>
        rw [Multiset.prod_cons, leadingCoeff_mul]
        exact mul_pos (hs q (Multiset.mem_cons_self _ _))
          (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
  have restPositive := prodPositive others fun q hq =>
    leading_coefficient_positive hm (h.2.1 q (hsplit.symm ▸ Multiset.mem_cons_of_mem hq))
  have eq : p * others.prod = standard m ^ n := by simpa [hsplit] using h.2.2
  have productOne : p.leadingCoeff * others.prod.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, eq]
    exact ((standard_monic hm).pow n).leadingCoeff
  have ppos := leading_coefficient_positive hm (h.2.1 p hp)
  have restGe : 1 ≤ others.prod.leadingCoeff := by omega
  have pLe := mul_le_mul_of_nonneg_left restGe ppos.le
  rw [mul_one, productOne] at pLe
  exact le_antisymm pLe (by omega)

noncomputable def expanded {ι α : Type*} [Fintype ι] (f : ι → α) (k : ι → ℕ) : Multiset α :=
  ∑ i : ι, Multiset.replicate (k i) (f i)

lemma multiset_count_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Multiset α) (a : α) :
    (∑ i ∈ s, f i).count a = ∑ i ∈ s, (f i).count a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, Multiset.count_add, ih]

lemma expanded_count {ι α : Type*} [Fintype ι] [DecidableEq α]
    {f : ι → α} (hf : Function.Injective f) (k : ι → ℕ) (i : ι) :
    (expanded f k).count (f i) = k i := by
  classical
  rw [expanded, multiset_count_sum, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hne : f j ≠ f i := fun h => hji (hf h)
    simp [Multiset.count_replicate, hne]
  · simp

lemma expanded_mem_range {ι α : Type*} [Fintype ι]
    {f : ι → α} {k : ι → ℕ} {a : α} (ha : a ∈ expanded f k) :
    a ∈ Set.range f := by
  obtain ⟨i, hi, hp⟩ := Multiset.mem_sum.mp ha
  exact ⟨i, (Multiset.mem_replicate.mp hp).2.symm⟩

lemma expanded_reconstruct {ι α : Type*} [Fintype ι] [DecidableEq α]
    {f : ι → α} (hf : Function.Injective f) (s : Multiset α)
    (range_s : ∀ a ∈ s, a ∈ Set.range f) :
    expanded f (fun i => s.count (f i)) = s := by
  classical
  apply Multiset.ext.mpr
  intro a
  by_cases h : a ∈ Set.range f
  · obtain ⟨i, rfl⟩ := h
    exact expanded_count hf _ i
  · rw [Multiset.count_eq_zero.mpr (fun ha => h (expanded_mem_range ha)),
      Multiset.count_eq_zero.mpr (fun ha => h (range_s a ha))]

lemma expanded_prod {ι α : Type*} [Fintype ι] [CommMonoid α]
    (f : ι → α) (k : ι → ℕ) :
    (expanded f k).prod = ∏ i : ι, f i^(k i) := by
  classical
  rw [expanded, Multiset.prod_sum]
  simp

lemma basicProduct_normalizedFactors {m : ℕ} (k : Option (Divisor m) → ℕ) :
    normalizedFactors (∏ i : Option (Divisor m), basicFactor i^(k i)) = expanded basicFactor k := by
  rw [← expanded_prod, normalizedFactors_prod_eq]
  · conv_rhs => rw [← Multiset.map_id (expanded basicFactor k)]
    apply Multiset.map_congr rfl
    intro a ha
    obtain ⟨i, rfl⟩ := expanded_mem_range ha
    exact (basicFactor_monic i).normalize_eq_self
  · intro a ha
    obtain ⟨i, rfl⟩ := expanded_mem_range ha
    exact basicFactor_irreducible i

lemma factorPolynomial_eq_basicProduct {m n : ℕ} (a : Divisor m → Fin (n + 1)) :
    factorPolynomial a = ∏ i : Option (Divisor m), basicFactor i ^
      (match i with | none => 1 | some d => (a d).val) := by
  rw [Fintype.prod_option]
  simp [factorPolynomial, basicFactor]

lemma factorPolynomial_injective (m n : ℕ) :
    Function.Injective (@factorPolynomial m n) := by
  classical
  intro a b h
  funext d
  apply Fin.ext
  have hprod := congrArg normalizedFactors h
  rw [factorPolynomial_eq_basicProduct, factorPolynomial_eq_basicProduct,
    basicProduct_normalizedFactors, basicProduct_normalizedFactors] at hprod
  have hcount := congrArg (Multiset.count (basicFactor (some d))) hprod
  simpa only [expanded_count (basicFactor_injective m)] using hcount


lemma relabeling_factor_count {m n : ℕ} (hm : 0 < m) {dice : Multiset ℤ[X]}
    (hd : isRelabeling n m dice) (i : Option (Divisor m)) :
    (dice.map fun p => (normalizedFactors p).count (basicFactor i)).sum = n := by
  classical
  have noZero : 0 ∉ dice := fun h0 => die_nonzero hm (hd.2.1 0 h0) rfl
  have eq := normalizedFactors_multiset_prod dice noZero
  rw [hd.2.2, standard_eq_basicProduct hm, ← Finset.prod_pow, basicProduct_normalizedFactors] at eq
  have hc := congrArg (Multiset.count (basicFactor i)) eq
  simpa only [expanded_count (basicFactor_injective m), Multiset.count_sum] using hc.symm

lemma relabeling_support {m n : ℕ} (hm : 0 < m) {dice : Multiset ℤ[X]}
    (hd : isRelabeling n m dice) {p : ℤ[X]} (hp : p ∈ dice) :
    ∀ f ∈ normalizedFactors p, f ∈ Set.range (@basicFactor m) := by
  intro f hf
  have pDvd : p ∣ standard m ^ n := hd.2.2 ▸ Multiset.dvd_prod hp
  have standardNZ := pow_ne_zero n (standard_monic hm).ne_zero
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (die_nonzero hm (hd.2.1 p hp))
      standardNZ).mp pDvd
  have hmem := Multiset.mem_of_le hle hf
  rw [standard_eq_basicProduct hm, ← Finset.prod_pow, basicProduct_normalizedFactors] at hmem
  exact expanded_mem_range hmem

lemma root_count_positive {m : ℕ} (hm : 0 < m) {p : ℤ[X]} (hp : isDie m p) :
    1 ≤ (normalizedFactors p).count X := by
  classical
  have hdiv : X ∣ p := X_dvd_iff.mpr hp.1
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors
      (X_ne_zero : (X : ℤ[X]) ≠ 0) (die_nonzero hm hp)).mp hdiv
  rw [normalizedFactors_irreducible irreducible_X, monic_X.normalize_eq_self] at hle
  simpa using (Multiset.le_iff_count.mp hle X)

lemma count_root_one {m n : ℕ} (hm : 0 < m) {dice : Multiset ℤ[X]}
    (hd : isRelabeling n m dice) {p : ℤ[X]} (hp : p ∈ dice) :
    (normalizedFactors p).count X = 1 := by
  classical
  have countSum := relabeling_factor_count hm hd none
  change (dice.map fun q => (normalizedFactors q).count X).sum = n at countSum
  obtain ⟨rest, eq⟩ := Multiset.exists_cons_of_mem hp
  have bound (s : Multiset ℤ[X]) (hs : ∀ q ∈ s, 1 ≤ (normalizedFactors q).count X) :
      s.card ≤ (s.map fun q => (normalizedFactors q).count X).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons q tail ih =>
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have qpos := hs q (Multiset.mem_cons_self _ _)
        have restPos := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
        omega
  have restBound := bound rest fun q hq =>
    root_count_positive hm (hd.2.1 q (eq.symm ▸ Multiset.mem_cons_of_mem hq))
  have hcard := hd.1
  rw [eq, Multiset.card_cons] at hcard
  rw [eq, Multiset.map_cons, Multiset.sum_cons] at countSum
  have ppos := root_count_positive hm (hd.2.1 p hp)
  omega

lemma factorPolynomial_covers_relabeling {m n : ℕ} (hm : 0 < m) {dice : Multiset ℤ[X]}
    (hd : isRelabeling n m dice) {p : ℤ[X]} (hp : p ∈ dice) :
    ∃ a : Divisor m → Fin (n + 1), isDie m (factorPolynomial a) ∧ factorPolynomial a = p := by
  classical
  let counts (i : Option (Divisor m)) := (normalizedFactors p).count (basicFactor i)
  have bounds (i : Option (Divisor m)) : counts i ≤ n := by
    rw [← relabeling_factor_count hm hd i]
    obtain ⟨rest, eq⟩ := Multiset.exists_cons_of_mem hp
    rw [eq, Multiset.map_cons, Multiset.sum_cons]
    exact Nat.le_add_right _ _
  let a (d : Divisor m) : Fin (n + 1) := ⟨counts (some d), by have := bounds (some d); omega⟩
  have factorEq : factorPolynomial a = p := by
    have hreconstruct := expanded_reconstruct (basicFactor_injective m) (normalizedFactors p)
      (relabeling_support hm hd hp)
    have hprod := congrArg Multiset.prod hreconstruct
    rw [expanded_prod, prod_normalizedFactors_eq (die_nonzero hm (hd.2.1 p hp)),
      (relabeling_monic hm hd p hp).normalize_eq_self] at hprod
    rw [factorPolynomial_eq_basicProduct, ← hprod]
    apply Finset.prod_congr rfl
    intro i hi
    cases i with
    | none =>
        have h := count_root_one hm hd hp
        change basicFactor (none : Option (Divisor m))^1 = basicFactor none ^ counts none
        rw [show counts none = 1 from h]
    | some d => rfl
  exact ⟨a, factorEq ▸ hd.2.1 p hp, factorEq⟩


end SameSizeDiceEnumeration
