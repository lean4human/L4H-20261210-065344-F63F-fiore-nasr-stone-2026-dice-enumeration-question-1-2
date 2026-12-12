import Mathlib

open scoped BigOperators

/-- A die of size m with positive integer labels, encoded by its face multiplicities. -/
def SameSizeDiceEnumeration.isDie (m : ℕ) (p : Polynomial ℤ) : Prop :=
  p.coeff 0 = 0 ∧ p.eval 1 = (m : ℤ) ∧
    ∀ i : Fin (p.natDegree + 1), 0 ≤ p.coeff i.val

/-- The outcomes of one standard m-sided die have labels 1 through m. -/
noncomputable def SameSizeDiceEnumeration.standard (m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (i + 1)

/-- A multiset forgets the order of the dice and retains repeated dice. -/
def SameSizeDiceEnumeration.isRelabeling (n m : ℕ) (dice : Multiset (Polynomial ℤ)) : Prop :=
  dice.card = n ∧
    (∀ p ∈ dice, SameSizeDiceEnumeration.isDie m p) ∧
    dice.prod = SameSizeDiceEnumeration.standard m ^ n

abbrev SameSizeDiceEnumeration.Divisor (m : ℕ) := ↥(m.divisors.erase 1)

/-- The exponent vector specifies the cyclotomic factors of a single die. -/
noncomputable def SameSizeDiceEnumeration.factorPolynomial {m n : ℕ}
    (a : SameSizeDiceEnumeration.Divisor m → Fin (n + 1)) : Polynomial ℤ :=
  Polynomial.X * ∏ d : SameSizeDiceEnumeration.Divisor m,
    (Polynomial.cyclotomic d.val ℤ) ^ (a d).val

/-- The coefficient of y^n with exponent n in each cyclotomic variable. -/
noncomputable def SameSizeDiceEnumeration.coefficientCount (n m : ℕ) : ℕ := by
  classical
  let candidates :=
    Finset.univ.filter (fun a : SameSizeDiceEnumeration.Divisor m → Fin (n + 1) =>
      SameSizeDiceEnumeration.isDie m (SameSizeDiceEnumeration.factorPolynomial a))
  let weight (a : SameSizeDiceEnumeration.Divisor m → Fin (n + 1)) :
      MvPolynomial (Option (SameSizeDiceEnumeration.Divisor m)) ℕ :=
    MvPolynomial.X none *
      ∏ d : SameSizeDiceEnumeration.Divisor m, MvPolynomial.X (some d) ^ (a d).val
  let generating := ∏ a ∈ candidates, ∑ k ∈ Finset.range (n + 1), weight a ^ k
  let degree : Option (SameSizeDiceEnumeration.Divisor m) →₀ ℕ :=
    Finsupp.single none n +
      ∑ d : SameSizeDiceEnumeration.Divisor m, Finsupp.single (some d) n
  exact (show AddMonoidAlgebra ℕ _ from generating).coeff degree

def wishpool_target_prop : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m →
    Nat.card {dice : Multiset (Polynomial ℤ) // SameSizeDiceEnumeration.isRelabeling n m dice} =
      SameSizeDiceEnumeration.coefficientCount n m
