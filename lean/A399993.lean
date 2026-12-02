import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-!
# Disproof of the OEIS A399993 Conjecture

Author: Shi Hanghang (Zhuhai, China)

OEIS A399993 defines `a(n)` (for `n ≥ 1`) as the least middle term `y^2` of a
three-term arithmetic progression of squares `x^2 < y^2 < z^2` (`x^2 + z^2 = 2 * y^2`)
such that `x^2`, `y^2`, and `z^2` each have exactly `6 * n - 3` divisors.

The entry conjectures that `a(n) = 169 * m_0(n)^2` for all `n ≥ 1`, where `m_0(n)`
is the least positive integer coprime to `7 * 13 * 17` such that `τ(m_0(n)^2) = 2 * n - 1`.

We formalize a complete disproof:
1. Concrete counterexample at `n = 284`:
   `(x, y, z) = (120120, 291720, 394680) = (7, 17, 23) * 17160` gives
   `a399993 284 ≤ 291720^2 < 308880^2 = a399993_conj_rhs 284` (with `conjM 284 = 23760`).
2. Infinite family of counterexamples: for every prime `p ≥ 7`, at
   `n(p) = (81 * p + 1) / 2`, the triple `(7, 17, 23) * (2^((p-1)/2) * 3 * 5 * 11 * 13)`
   has middle square `(36465 * 2^((p-1)/2))^2 < (13 * conjM n(p))^2`.
3. Consequently, the A399993 conjecture fails for infinitely many `n`.
-/

open scoped BigOperators

section Definitions

/-- `IsValidMiddleSquare n B` holds iff `B = y^2` is the middle term of an arithmetic
progression of three squares `x^2 < y^2 < z^2` each having `6 * n - 3` divisors. -/
def IsValidMiddleSquare (n B : ℕ) : Prop :=
  ∃ x y z : ℕ,
    x < y ∧ y < z ∧ B = y ^ 2 ∧ x ^ 2 + z ^ 2 = 2 * y ^ 2 ∧
    (x ^ 2).divisors.card = 6 * n - 3 ∧
    (y ^ 2).divisors.card = 6 * n - 3 ∧
    (z ^ 2).divisors.card = 6 * n - 3

/-- `IsConjM n m` holds iff `m > 0`, `m` is coprime to `7 * 13 * 17`, and `τ(m^2) = 2 * n - 1`. -/
def IsConjM (n m : ℕ) : Prop :=
  0 < m ∧ Nat.Coprime m (7 * 13 * 17) ∧ (m ^ 2).divisors.card = 2 * n - 1

lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.card_divisors (pow_ne_zero _ hp.ne_zero),
        Nat.primeFactors_pow p (Nat.succ_ne_zero k),
        hp.primeFactors, Finset.prod_singleton,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hp.factorization_self, mul_one]

lemma card_divisors_sq {m : ℕ} (hm : m ≠ 0) :
    (m ^ 2).divisors.card = ∏ q ∈ m.primeFactors, (2 * m.factorization q + 1) := by
  rw [Nat.card_divisors (pow_ne_zero 2 hm), Nat.primeFactors_pow m (by decide),
      Nat.factorization_pow]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp [Finsupp.smul_apply]

lemma prod_primeFactors_pow_eq {m : ℕ} (hm : m ≠ 0) :
    (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  rwa [Finsupp.prod, Nat.support_factorization] at h

lemma card_divisors_prime_mul_sq {q m : ℕ} (hq : q.Prime) (hcop : q.Coprime m) :
    ((q * m) ^ 2).divisors.card = 3 * (m ^ 2).divisors.card := by
  rw [mul_pow, (hcop.pow 2 2).card_divisors_mul, card_divisors_prime_pow hq 2]

lemma exists_conj_m (n : ℕ) (hn : 1 ≤ n) : ∃ m : ℕ, IsConjM n m := by
  refine ⟨2 ^ (n - 1), by positivity, Nat.Coprime.pow_left _ (by decide), ?_⟩
  rw [← pow_mul, card_divisors_prime_pow Nat.prime_two]
  omega

lemma exists_valid_middle_square (n : ℕ) (hn : 1 ≤ n) : ∃ B : ℕ, IsValidMiddleSquare n B := by
  let m := 2 ^ (n - 1)
  have hm_sq : (m ^ 2).divisors.card = 2 * n - 1 := by
    dsimp [m]
    rw [← pow_mul, card_divisors_prime_pow Nat.prime_two]
    omega
  have h7 : Nat.Coprime 7 m := Nat.Coprime.pow_right _ (by decide)
  have h13 : Nat.Coprime 13 m := Nat.Coprime.pow_right _ (by decide)
  have h17 : Nat.Coprime 17 m := Nat.Coprime.pow_right _ (by decide)
  refine ⟨(13 * m) ^ 2, 7 * m, 13 * m, 17 * m, ?_, ?_, rfl, by ring, ?_, ?_, ?_⟩
  · have : 0 < m := by positivity
    omega
  · have : 0 < m := by positivity
    omega
  · rw [card_divisors_prime_mul_sq (by decide) h7, hm_sq]; omega
  · rw [card_divisors_prime_mul_sq (by decide) h13, hm_sq]; omega
  · rw [card_divisors_prime_mul_sq (by decide) h17, hm_sq]; omega

section
open Classical

/-- The OEIS A399993 sequence `a(n)` for `n ≥ 1`. -/
noncomputable def a399993 (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  Nat.find (exists_valid_middle_square n hn)

/-- The conjectured minimal multiplier `m_0(n)` for `n ≥ 1`. -/
noncomputable def conjM (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  Nat.find (exists_conj_m n hn)

/-- The conjectured value `169 * m_0(n)^2` in OEIS A399993. -/
noncomputable def a399993_conj_rhs (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  169 * (conjM n hn) ^ 2

end

end Definitions

section WitnessFamily

/-- Explicit witness multiplier `m'(p) = 2^((p-1)/2) * 3 * 5 * 11 * 13`. -/
def witnessM (p : ℕ) : ℕ :=
  2 ^ ((p - 1) / 2) * 3 * 5 * 11 * 13

lemma two_mul_half_pred {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    2 * ((p - 1) / 2) + 1 = p := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  omega

lemma witnessM_sq_divisors {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ((witnessM p) ^ 2).divisors.card = 81 * p := by
  unfold witnessM
  have c23 : (2 ^ ((p - 1) / 2)).Coprime 3 := Nat.Coprime.pow_left _ (by decide)
  have c23_5 : (2 ^ ((p - 1) / 2) * 3).Coprime 5 :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (by decide)
  have c235_11 : (2 ^ ((p - 1) / 2) * 3 * 5).Coprime 11 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (by decide)) (by decide)
  have c23511_13 : (2 ^ ((p - 1) / 2) * 3 * 5 * 11).Coprime 13 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (by decide))
        (by decide))
      (by decide)
  rw [mul_pow, (c23511_13.pow 2 2).card_divisors_mul,
      mul_pow, (c235_11.pow 2 2).card_divisors_mul,
      mul_pow, (c23_5.pow 2 2).card_divisors_mul,
      mul_pow, (c23.pow 2 2).card_divisors_mul,
      ← pow_mul,
      card_divisors_prime_pow Nat.prime_two,
      card_divisors_prime_pow (by decide) 2,
      card_divisors_prime_pow (by decide) 2,
      card_divisors_prime_pow (by decide) 2,
      card_divisors_prime_pow (by decide) 2]
  have h2k : ((p - 1) / 2) * 2 + 1 = p := by
    have := two_mul_half_pred hp hp7
    omega
  rw [h2k]
  ring

lemma witnessM_coprime {p q : ℕ} (hq : q ∈ ({7, 17, 23} : Finset ℕ)) :
    Nat.Coprime q (witnessM p) := by
  unfold witnessM
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact (((Nat.Coprime.pow_right _ (by decide)).mul_right (by decide)).mul_right
      (by decide)).mul_right (by decide) |>.mul_right (by decide)
  · rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (((Nat.Coprime.pow_right _ (by decide)).mul_right (by decide)).mul_right
        (by decide)).mul_right (by decide) |>.mul_right (by decide)
    · rw [Finset.mem_singleton.mp hq]
      exact (((Nat.Coprime.pow_right _ (by decide)).mul_right (by decide)).mul_right
        (by decide)).mul_right (by decide) |>.mul_right (by decide)

lemma witness_family_valid {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    IsValidMiddleSquare ((81 * p + 1) / 2) ((17 * witnessM p) ^ 2) := by
  have hm_pos : 0 < witnessM p := by unfold witnessM; positivity
  have hm_sq : ((witnessM p) ^ 2).divisors.card = 81 * p := witnessM_sq_divisors hp hp7
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h6n : 6 * ((81 * p + 1) / 2) - 3 = 243 * p := by omega
  have h7 : Nat.Coprime 7 (witnessM p) := witnessM_coprime (by simp)
  have h17 : Nat.Coprime 17 (witnessM p) := witnessM_coprime (by simp)
  have h23 : Nat.Coprime 23 (witnessM p) := witnessM_coprime (by simp)
  refine ⟨7 * witnessM p, 17 * witnessM p, 23 * witnessM p,
    by omega, by omega, rfl, by ring, ?_, ?_, ?_⟩
  · rw [card_divisors_prime_mul_sq (by decide) h7, hm_sq, h6n]; ring
  · rw [card_divisors_prime_mul_sq (by decide) h17, hm_sq, h6n]; ring
  · rw [card_divisors_prime_mul_sq (by decide) h23, hm_sq, h6n]; ring

end WitnessFamily

section PrimeProductBounds

/-- If every element of `S₀` is at most `B` and every element of `T \ S₀` is at least `B`,
then `∏ q ∈ T, q ≥ (∏ s ∈ S₀, s) * B ^ (T.card - S₀.card)`. -/
lemma prod_ge_of_small_set {T S₀ : Finset ℕ} {B : ℕ}
    (hS₀_le : ∀ s ∈ S₀, s ≤ B)
    (hT_ge : ∀ q ∈ T \ S₀, B ≤ q)
    (hcard : S₀.card ≤ T.card) :
    (∏ s ∈ S₀, s) * B ^ (T.card - S₀.card) ≤ ∏ q ∈ T, q := by
  have hT_split : (∏ q ∈ T, q) = (∏ q ∈ T ∩ S₀, q) * (∏ q ∈ T \ S₀, q) := by
    rw [← Finset.prod_inter_mul_prod_sdiff T S₀]
  have hS₀_split : (∏ s ∈ S₀, s) = (∏ s ∈ T ∩ S₀, s) * (∏ s ∈ S₀ \ T, s) := by
    rw [← Finset.prod_inter_mul_prod_sdiff S₀ T, Finset.inter_comm]
  have hcard_eq : (T \ S₀).card = (S₀ \ T).card + (T.card - S₀.card) := by
    have h1 := Finset.card_sdiff_add_card_inter T S₀
    have h2 := Finset.card_sdiff_add_card_inter S₀ T
    rw [Finset.inter_comm] at h2
    omega
  have h_sdiff_le : ∏ s ∈ S₀ \ T, s ≤ B ^ (S₀ \ T).card := by
    calc ∏ s ∈ S₀ \ T, s
        ≤ ∏ _s ∈ S₀ \ T, B := Finset.prod_le_prod fun s hs =>
          hS₀_le s (Finset.mem_sdiff.mp hs).1
      _ = B ^ (S₀ \ T).card := Finset.prod_const B
  have h_tdiff_ge : B ^ (T \ S₀).card ≤ ∏ q ∈ T \ S₀, q := by
    calc B ^ (T \ S₀).card
        = ∏ _q ∈ T \ S₀, B := (Finset.prod_const B).symm
      _ ≤ ∏ q ∈ T \ S₀, q := Finset.prod_le_prod hT_ge
  rw [hT_split, hS₀_split, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  calc (∏ s ∈ S₀ \ T, s) * B ^ (T.card - S₀.card)
      ≤ B ^ (S₀ \ T).card * B ^ (T.card - S₀.card) := Nat.mul_le_mul_right _ h_sdiff_le
    _ = B ^ (T \ S₀).card := by rw [← pow_add, ← hcard_eq]
    _ ≤ ∏ q ∈ T \ S₀, q := h_tdiff_ge

lemma prod_five_primes_avoid_7_13_17 {T : Finset ℕ} (hcard : T.card = 5)
    (hprime : ∀ q ∈ T, q.Prime) (h7 : 7 ∉ T) (h13 : 13 ∉ T) (h17 : 17 ∉ T) :
    6270 ≤ ∏ q ∈ T, q := by
  let S₀ : Finset ℕ := {2, 3, 5, 11}
  have hle : ∀ s ∈ S₀, s ≤ 19 := by decide
  have hge : ∀ q ∈ T \ S₀, 19 ≤ q := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqS₀⟩
    have hqp := hprime q hqT
    by_contra! hlt
    interval_cases q <;>
      first
      | exact absurd hqp (by decide)
      | (exfalso; apply hqS₀; decide)
      | contradiction
  have hsub := prod_ge_of_small_set hle hge (by rw [hcard]; decide)
  have heval : (∏ s ∈ S₀, s) * 19 ^ (T.card - S₀.card) = 6270 := by
    rw [hcard]; decide
  omega

lemma prod_four_primes_avoid_7_13_17 {T : Finset ℕ} (hcard : T.card = 4)
    (hprime : ∀ q ∈ T, q.Prime) (h7 : 7 ∉ T) (_h13 : 13 ∉ T) (_h17 : 17 ∉ T) :
    330 ≤ ∏ q ∈ T, q := by
  let S₀ : Finset ℕ := {2, 3, 5}
  have hle : ∀ s ∈ S₀, s ≤ 11 := by decide
  have hge : ∀ q ∈ T \ S₀, 11 ≤ q := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqS₀⟩
    have hqp := hprime q hqT
    by_contra! hlt
    interval_cases q <;>
      first
      | exact absurd hqp (by decide)
      | (exfalso; apply hqS₀; decide)
      | contradiction
  have hsub := prod_ge_of_small_set hle hge (by rw [hcard]; decide)
  have heval : (∏ s ∈ S₀, s) * 11 ^ (T.card - S₀.card) = 330 := by
    rw [hcard]; decide
  omega

lemma prod_three_odd_primes_avoid_7_13_17 {T : Finset ℕ} (hcard : T.card = 3)
    (hprime : ∀ q ∈ T, q.Prime) (h2 : 2 ∉ T) (h7 : 7 ∉ T) (_h13 : 13 ∉ T) (_h17 : 17 ∉ T) :
    165 ≤ ∏ q ∈ T, q := by
  let S₀ : Finset ℕ := {3, 5}
  have hle : ∀ s ∈ S₀, s ≤ 11 := by decide
  have hge : ∀ q ∈ T \ S₀, 11 ≤ q := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqS₀⟩
    have hqp := hprime q hqT
    by_contra! hlt
    interval_cases q <;>
      first
      | exact absurd hqp (by decide)
      | (exfalso; apply hqS₀; decide)
      | contradiction
  have hsub := prod_ge_of_small_set hle hge (by rw [hcard]; decide)
  have heval : (∏ s ∈ S₀, s) * 11 ^ (T.card - S₀.card) = 165 := by
    rw [hcard]; decide
  omega

lemma prod_three_odd_primes {T : Finset ℕ} (hcard : T.card = 3)
    (hprime : ∀ q ∈ T, q.Prime) (h2 : 2 ∉ T) :
    105 ≤ ∏ q ∈ T, q := by
  let S₀ : Finset ℕ := {3, 5}
  have hle : ∀ s ∈ S₀, s ≤ 7 := by decide
  have hge : ∀ q ∈ T \ S₀, 7 ≤ q := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqS₀⟩
    have hqp := hprime q hqT
    by_contra! hlt
    interval_cases q <;>
      first
      | exact absurd hqp (by decide)
      | (exfalso; apply hqS₀; decide)
      | contradiction
  have hsub := prod_ge_of_small_set hle hge (by rw [hcard]; decide)
  have heval : (∏ s ∈ S₀, s) * 7 ^ (T.card - S₀.card) = 105 := by
    rw [hcard]; decide
  omega

lemma prod_two_odd_primes {T : Finset ℕ} (hcard : T.card = 2)
    (hprime : ∀ q ∈ T, q.Prime) (h2 : 2 ∉ T) :
    15 ≤ ∏ q ∈ T, q := by
  let S₀ : Finset ℕ := {3}
  have hle : ∀ s ∈ S₀, s ≤ 5 := by decide
  have hge : ∀ q ∈ T \ S₀, 5 ≤ q := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqS₀⟩
    have hqp := hprime q hqT
    by_contra! hlt
    interval_cases q <;>
      first
      | exact absurd hqp (by decide)
      | (exfalso; apply hqS₀; decide)
      | contradiction
  have hsub := prod_ge_of_small_set hle hge (by rw [hcard]; decide)
  have heval : (∏ s ∈ S₀, s) * 5 ^ (T.card - S₀.card) = 15 := by
    rw [hcard]; decide
  omega

lemma prod_two_primes {T : Finset ℕ} (hcard : T.card = 2)
    (hprime : ∀ q ∈ T, q.Prime) :
    6 ≤ ∏ q ∈ T, q := by
  let S₀ : Finset ℕ := {2}
  have hle : ∀ s ∈ S₀, s ≤ 3 := by decide
  have hge : ∀ q ∈ T \ S₀, 3 ≤ q := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqS₀⟩
    have hqp := hprime q hqT
    by_contra! hlt
    interval_cases q <;>
      first
      | exact absurd hqp (by decide)
      | (exfalso; apply hqS₀; decide)
  have hsub := prod_ge_of_small_set hle hge (by rw [hcard]; decide)
  have heval : (∏ s ∈ S₀, s) * 3 ^ (T.card - S₀.card) = 6 := by
    rw [hcard]; decide
  omega

end PrimeProductBounds

section LowerBound

lemma pow3_mul3_add1_ge (k : ℕ) (hk : 3 ≤ k) :
    7381 * 2 ^ k ≤ 3 ^ (3 * k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 3 ^ (3 * (k + 1) + 1) = 27 * 3 ^ (3 * k + 1) := by ring
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma eight_mul_pow3_pred_ge (k : ℕ) (hk : 3 ≤ k) :
    9 * 2 ^ k ≤ 8 * 3 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 3 ^ (k + 1 - 1) = 3 * 3 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ']
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma eight_mul_pow3_ge (k : ℕ) (hk : 3 ≤ k) :
    27 * 2 ^ k ≤ 8 * 3 ^ k := by
  have h := eight_mul_pow3_pred_ge k hk
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  omega

lemma pow2_3k1_ge (k : ℕ) (hk : 3 ≤ k) :
    128 * 2 ^ k ≤ 2 ^ (3 * k + 1) := by
  have hsplit : 2 ^ (3 * k + 1) = 2 ^ (2 * k + 1) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have hpow : 128 ≤ 2 ^ (2 * k + 1) := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hsplit]
  exact Nat.mul_le_mul_right _ hpow

lemma pow2_9k4_ge (k : ℕ) (hk : 3 ≤ k) :
    2 ^ 28 * 2 ^ k ≤ 2 ^ (9 * k + 4) := by
  have hsplit : 2 ^ (9 * k + 4) = 2 ^ (8 * k + 4) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have hpow : 2 ^ 28 ≤ 2 ^ (8 * k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hsplit]
  exact Nat.mul_le_mul_right _ hpow

lemma prod_pow_ge_prod {S : Finset ℕ} {e : ℕ → ℕ} (he : ∀ q ∈ S, 1 ≤ e q) :
    ∏ q ∈ S, q ≤ ∏ q ∈ S, q ^ e q := by
  refine Finset.prod_le_prod fun q hq => ?_
  exact Nat.le_self_pow (Nat.ne_of_gt (he q hq)) q

lemma prod_pow_erase_ge_prod_mul {S : Finset ℕ} {q₁ : ℕ} (hq₁ : q₁ ∈ S) {e : ℕ → ℕ}
    (he : ∀ q ∈ S, 1 ≤ e q) :
    (∏ q ∈ S, q) * q₁ ^ (e q₁ - 1) ≤ ∏ q ∈ S, q ^ e q := by
  rw [← Finset.mul_prod_erase S _ hq₁, ← Finset.mul_prod_erase S _ hq₁]
  have hq₁_pow : q₁ ^ e q₁ = q₁ * q₁ ^ (e q₁ - 1) := by
    conv_lhs => rw [show e q₁ = 1 + (e q₁ - 1) by have := he q₁ hq₁; omega, pow_add, pow_one]
  rw [hq₁_pow]
  calc q₁ * (∏ x ∈ S.erase q₁, x) * q₁ ^ (e q₁ - 1)
      = q₁ * q₁ ^ (e q₁ - 1) * (∏ x ∈ S.erase q₁, x) := by ring
    _ ≤ q₁ * q₁ ^ (e q₁ - 1) * (∏ x ∈ S.erase q₁, x ^ e x) :=
        Nat.mul_le_mul_left _ (prod_pow_ge_prod fun q hq => he q (Finset.mem_of_mem_erase hq))

lemma prod_three_eq_27 {S : Finset ℕ} {f : ℕ → ℕ}
    (hf3 : ∀ q ∈ S, f q = 3) (hprod : ∏ q ∈ S, f q = 27) : S.card = 3 := by
  have h : 3 ^ S.card = 27 := by
    calc 3 ^ S.card = ∏ _q ∈ S, 3 := (Finset.prod_const 3).symm
      _ = ∏ q ∈ S, f q := Finset.prod_congr rfl fun q hq => (hf3 q hq).symm
      _ = 27 := hprod
  by_contra hne
  have hlt_or_gt : S.card < 3 ∨ 3 < S.card := Nat.lt_or_gt_of_ne hne
  rcases hlt_or_gt with hlt | hgt
  · have : 3 ^ S.card ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have : 3 ^ 4 ≤ 3 ^ S.card := Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma prod_three_eq_9 {S : Finset ℕ} {f : ℕ → ℕ}
    (hf3 : ∀ q ∈ S, f q = 3) (hprod : ∏ q ∈ S, f q = 9) : S.card = 2 := by
  have h : 3 ^ S.card = 9 := by
    calc 3 ^ S.card = ∏ _q ∈ S, 3 := (Finset.prod_const 3).symm
      _ = ∏ q ∈ S, f q := Finset.prod_congr rfl fun q hq => (hf3 q hq).symm
      _ = 9 := hprod
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : 3 ^ S.card ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have : 3 ^ 3 ≤ 3 ^ S.card := Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma prod_three_eq_81 {S : Finset ℕ} {f : ℕ → ℕ}
    (hf3 : ∀ q ∈ S, f q = 3) (hprod : ∏ q ∈ S, f q = 81) : S.card = 4 := by
  have h : 3 ^ S.card = 81 := by
    calc 3 ^ S.card = ∏ _q ∈ S, 3 := (Finset.prod_const 3).symm
      _ = ∏ q ∈ S, f q := Finset.prod_congr rfl fun q hq => (hf3 q hq).symm
      _ = 81 := hprod
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : 3 ^ S.card ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have : 3 ^ 5 ≤ 3 ^ S.card := Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma dvd_81_values {d : ℕ} (hd : d ∣ 81) (hge : 3 ≤ d) :
    d = 3 ∨ d = 9 ∨ d = 27 ∨ d = 81 := by
  rcases hd with ⟨r, hr⟩
  have hr_pos : 1 ≤ r := by nlinarith
  have hd_le : d ≤ 81 := by nlinarith
  interval_cases d <;> omega

lemma dvd_27_values {d : ℕ} (hd : d ∣ 27) (hge : 3 ≤ d) :
    d = 3 ∨ d = 9 ∨ d = 27 := by
  rcases hd with ⟨r, hr⟩
  have hr_pos : 1 ≤ r := by nlinarith
  have hd_le : d ≤ 27 := by nlinarith
  interval_cases d <;> omega

lemma dvd_9_values {d : ℕ} (hd : d ∣ 9) (hge : 3 ≤ d) :
    d = 3 ∨ d = 9 := by
  rcases hd with ⟨r, hr⟩
  have hr_pos : 1 ≤ r := by nlinarith
  have hd_le : d ≤ 9 := by nlinarith
  interval_cases d <;> omega

lemma prime_exists_mem_dvd_prod {p : ℕ} (hp : p.Prime) {T : Finset ℕ} {f : ℕ → ℕ}
    (hdvd : p ∣ ∏ q ∈ T, f q) : ∃ q ∈ T, p ∣ f q := by
  induction T using Finset.induction_on with
  | empty => simp at hdvd; exact absurd hdvd hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨q, hqs, hqd⟩ := ih h2
      exact ⟨q, Finset.mem_insert_of_mem hqs, hqd⟩

/-- Universal lower bound on any conjectured multiplier `m` at `n = (81 * p + 1) / 2`:
for every prime `p ≥ 7`, `2970 * 2 ^ ((p - 1) / 2) ≤ m`.
Note that at `p = 7` this yields `23760 ≤ m` (which is exact), and for all `p ≥ 7`
it yields `2805 * 2 ^ ((p - 1) / 2) < m`, i.e., `17 * witnessM p < 13 * m`. -/
theorem conjM_lower_bound_family {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {m : ℕ} (hm : IsConjM ((81 * p + 1) / 2) m) :
    2970 * 2 ^ ((p - 1) / 2) ≤ m := by
  set k := (p - 1) / 2
  have hk3 : 3 ≤ k := by dsimp [k]; omega
  have hp_eq : p = 2 * k + 1 := by
    have := two_mul_half_pred hp hp7
    omega
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm.1
  have hm_cop : Nat.Coprime m (7 * 13 * 17) := hm.2.1
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2n1 : 2 * ((81 * p + 1) / 2) - 1 = 81 * p := by omega
  have htau : (∏ q ∈ m.primeFactors, (2 * m.factorization q + 1)) = 81 * p := by
    rw [← card_divisors_sq hm_ne, hm.2.2, h2n1]
  have hm_prod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    prod_primeFactors_pow_eq hm_ne

  have hprime_pf : ∀ q ∈ m.primeFactors, q.Prime :=
    fun q hq => (Nat.mem_primeFactors.mp hq).1
  have hge2_pf : ∀ q ∈ m.primeFactors, 2 ≤ q :=
    fun q hq => (hprime_pf q hq).two_le
  have he_pos : ∀ q ∈ m.primeFactors, 1 ≤ m.factorization q := by
    intro q hq
    have hmem := Nat.mem_primeFactors.mp hq
    exact Nat.Prime.factorization_pos_of_dvd hmem.1 hm_ne hmem.2.1
  have h_avoid : ∀ {a : ℕ}, a ∣ 7 * 13 * 17 → a ≠ 1 → a ∉ m.primeFactors := by
    intro a hadvd ha1 hmem
    have hq_dvd : a ∣ m := (Nat.mem_primeFactors.mp hmem).2.1
    have hgcd_dvd : a ∣ Nat.gcd m (7 * 13 * 17) := Nat.dvd_gcd hq_dvd hadvd
    rw [hm_cop.gcd_eq_one] at hgcd_dvd
    exact ha1 (Nat.dvd_one.mp hgcd_dvd)
  have hnot7 : 7 ∉ m.primeFactors := h_avoid (by decide) (by decide)
  have hnot13 : 13 ∉ m.primeFactors := h_avoid (by decide) (by decide)
  have hnot17 : 17 ∉ m.primeFactors := h_avoid (by decide) (by decide)

  -- Pick a prime factor `q₀` of `m` whose `(2 * e q₀ + 1)` is divisible by `p`.
  have hp_dvd_prod : p ∣ ∏ q ∈ m.primeFactors, (2 * m.factorization q + 1) := by
    rw [htau]; exact ⟨81, by ring⟩
  obtain ⟨q₀, hq₀, hpdvd⟩ := prime_exists_mem_dvd_prod hp hp_dvd_prod
  rcases hpdvd with ⟨c₀, hc₀⟩
  set S := m.primeFactors.erase q₀
  have hsplit_tau :
      (2 * m.factorization q₀ + 1) * (∏ q ∈ S, (2 * m.factorization q + 1)) = 81 * p := by
    dsimp [S]
    rw [Finset.mul_prod_erase m.primeFactors (fun q => 2 * m.factorization q + 1) hq₀, htau]
  have hc₀_prod : c₀ * (∏ q ∈ S, (2 * m.factorization q + 1)) = 81 := by
    have h1 : p * (c₀ * ∏ q ∈ S, (2 * m.factorization q + 1)) = p * 81 := by
      calc p * (c₀ * ∏ q ∈ S, (2 * m.factorization q + 1))
          = (p * c₀) * ∏ q ∈ S, (2 * m.factorization q + 1) := by ring
        _ = (2 * m.factorization q₀ + 1) * ∏ q ∈ S, (2 * m.factorization q + 1) := by rw [← hc₀]
        _ = 81 * p := hsplit_tau
        _ = p * 81 := by ring
    exact Nat.mul_left_cancel hp.pos h1
  have hm_split : q₀ ^ m.factorization q₀ * (∏ q ∈ S, q ^ m.factorization q) = m := by
    dsimp [S]
    rw [Finset.mul_prod_erase m.primeFactors (fun q => q ^ m.factorization q) hq₀, hm_prod]

  have hc₀_dvd : c₀ ∣ 81 := ⟨∏ q ∈ S, (2 * m.factorization q + 1), hc₀_prod.symm⟩
  have hc₀_pos : 1 ≤ c₀ := by nlinarith [hc₀_prod]
  have hc₀_odd : c₀ % 2 = 1 := by
    have hmod : (p * c₀) % 2 = 1 := by rw [← hc₀]; omega
    rw [Nat.mul_mod, hodd_p] at hmod
    omega
  have hc₀_cases : c₀ = 1 ∨ c₀ = 3 ∨ 9 ≤ c₀ := by
    rcases hc₀_dvd with ⟨r, hr⟩
    have hr_pos : 1 ≤ r := by
      rcases r with _ | r
      · simp at hr
      · omega
    have : c₀ ≤ 81 := by nlinarith [hr, hr_pos]
    interval_cases c₀ <;> omega

  rcases hc₀_cases with rfl | rfl | hc₀9
  · -- Case `c₀ = 1`: `e q₀ = k`, `∏ q ∈ S, (2 * e q + 1) = 81`.
    have he₀ : m.factorization q₀ = k := by omega
    have hS_prod : ∏ q ∈ S, (2 * m.factorization q + 1) = 81 := by simpa using hc₀_prod
    have hS_dvd : ∀ q ∈ S, (2 * m.factorization q + 1) ∣ 81 := fun q hq =>
      Finset.dvd_prod_of_mem _ hq |>.trans (by rw [hS_prod])
    have hS_ge3 : ∀ q ∈ S, 3 ≤ 2 * m.factorization q + 1 := fun q hq => by
      have := he_pos q (Finset.mem_of_mem_erase hq); omega

    by_cases hA : ∃ q₁ ∈ S, 27 ≤ 2 * m.factorization q₁ + 1
    · -- Subcase A: some `q₁ ∈ S` has `e q₁ ≥ 13`.
      obtain ⟨q₁, hq₁, hq₁_ge⟩ := hA
      have he₁ : 13 ≤ m.factorization q₁ := by omega
      have hq₀_ge : 2 ≤ q₀ := hge2_pf q₀ hq₀
      have hq₁_ge2 : 2 ≤ q₁ := hge2_pf q₁ (Finset.mem_of_mem_erase hq₁)
      have hS_ge_q₁ : q₁ ^ m.factorization q₁ ≤ ∏ q ∈ S, q ^ m.factorization q :=
        Finset.single_le_prod
          (fun q hq => Nat.one_le_pow _ _ (Nat.Prime.pos (hprime_pf q (Finset.mem_of_mem_erase hq))))
          hq₁
      have hm_ge : 2 ^ k * 2 ^ 13 ≤ m := by
        calc 2 ^ k * 2 ^ 13
            ≤ q₀ ^ m.factorization q₀ * q₁ ^ m.factorization q₁ := by
              rw [he₀]
              exact Nat.mul_le_mul (Nat.pow_le_pow_left hq₀_ge k)
                ((Nat.pow_le_pow_left hq₁_ge2 13).trans (Nat.pow_le_pow_right (by omega) he₁))
          _ ≤ q₀ ^ m.factorization q₀ * ∏ q ∈ S, q ^ m.factorization q :=
              Nat.mul_le_mul_left _ hS_ge_q₁
          _ = m := hm_split
      calc 2970 * 2 ^ k
          ≤ 2 ^ 13 * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ k * 2 ^ 13 := by ring
        _ ≤ m := hm_ge
    · push Not at hA
      by_cases hB : ∃ q₁ ∈ S, 2 * m.factorization q₁ + 1 = 9
      · -- Subcase B: some `q₁ ∈ S` has `e q₁ = 4`, remaining product in `S.erase q₁` is `9`.
        obtain ⟨q₁, hq₁, hq₁_eq⟩ := hB
        have hq₁_pf : q₁ ∈ m.primeFactors := Finset.mem_of_mem_erase hq₁
        have he₁ : m.factorization q₁ = 4 := by omega
        set T := S.erase q₁
        have hT_prod : ∏ q ∈ T, (2 * m.factorization q + 1) = 9 := by
          have hs : (2 * m.factorization q₁ + 1) * ∏ q ∈ T, (2 * m.factorization q + 1) =
              ∏ q ∈ S, (2 * m.factorization q + 1) := by
            dsimp [T]; exact Finset.mul_prod_erase S (fun q => 2 * m.factorization q + 1) hq₁
          rw [hq₁_eq, hS_prod] at hs
          omega
        have hT_dvd : ∀ q ∈ T, (2 * m.factorization q + 1) ∣ 9 := fun q hq =>
          Finset.dvd_prod_of_mem _ hq |>.trans (by rw [hT_prod])
        have hT_ge3 : ∀ q ∈ T, 3 ≤ 2 * m.factorization q + 1 := fun q hq => by
          have := he_pos q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)); omega
        by_cases hB1 : ∃ q₂ ∈ T, 2 * m.factorization q₂ + 1 = 9
        · -- Subcase B1: `e q₂ = 4`.
          obtain ⟨q₂, hq₂, hq₂_eq⟩ := hB1
          have hq₂_pf : q₂ ∈ m.primeFactors :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq₂)
          have he₂ : m.factorization q₂ = 4 := by omega
          have hq₁_ne_q₂ : q₁ ≠ q₂ := (Finset.mem_erase.mp hq₂).1.symm
          have hq₁_ne_q₀ : q₁ ≠ q₀ := (Finset.mem_erase.mp hq₁).1
          have hq₂_ne_q₀ : q₂ ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hq₂)).1
          have hS_ge_pair : q₁ ^ 4 * q₂ ^ 4 ≤ ∏ q ∈ S, q ^ m.factorization q := by
            have hT_ge_q₂ : q₂ ^ 4 ≤ ∏ q ∈ T, q ^ m.factorization q := by
              rw [← he₂]
              exact Finset.single_le_prod
                (fun q hq => Nat.one_le_pow _ _
                  (Nat.Prime.pos (hprime_pf q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))))
                hq₂
            calc q₁ ^ 4 * q₂ ^ 4
                ≤ q₁ ^ m.factorization q₁ * ∏ q ∈ T, q ^ m.factorization q := by
                  rw [he₁]; exact Nat.mul_le_mul_left _ hT_ge_q₂
              _ = ∏ q ∈ S, q ^ m.factorization q := by
                  dsimp [T]
                  exact Finset.mul_prod_erase S (fun q => q ^ m.factorization q) hq₁
          by_cases hq₀2 : q₀ = 2
          · have hpair_prod : 15 ≤ q₁ * q₂ := by
              have hcard2 : ({q₁, q₂} : Finset ℕ).card = 2 :=
                Finset.card_pair hq₁_ne_q₂
              have hpr : ∀ q ∈ ({q₁, q₂} : Finset ℕ), q.Prime := by
                intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hq
                · exact hprime_pf q hq₁_pf
                · rw [Finset.mem_singleton.mp hq]; exact hprime_pf q₂ hq₂_pf
              have hn2 : 2 ∉ ({q₁, q₂} : Finset ℕ) := by
                intro h
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact hq₁_ne_q₀ (by rw [hq₀2, h1])
                · exact hq₂_ne_q₀ (by rw [hq₀2, Finset.mem_singleton.mp h2])
              have hp2 := prod_two_odd_primes hcard2 hpr hn2
              rwa [Finset.prod_pair hq₁_ne_q₂] at hp2
            have hpow4 : 15 ^ 4 ≤ q₁ ^ 4 * q₂ ^ 4 := by
              rw [← mul_pow]; exact Nat.pow_le_pow_left hpair_prod 4
            calc 2970 * 2 ^ k
                ≤ 15 ^ 4 * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
              _ = 2 ^ k * 15 ^ 4 := by ring
              _ ≤ q₀ ^ m.factorization q₀ * (q₁ ^ 4 * q₂ ^ 4) := by
                  rw [he₀, hq₀2]; exact Nat.mul_le_mul_left _ hpow4
              _ ≤ q₀ ^ m.factorization q₀ * ∏ q ∈ S, q ^ m.factorization q :=
                  Nat.mul_le_mul_left _ hS_ge_pair
              _ = m := hm_split
          · have hq₀3 : 3 ≤ q₀ := by
              have h2 := hge2_pf q₀ hq₀; omega
            have hpair_prod : 6 ≤ q₁ * q₂ := by
              have hcard2 : ({q₁, q₂} : Finset ℕ).card = 2 :=
                Finset.card_pair hq₁_ne_q₂
              have hpr : ∀ q ∈ ({q₁, q₂} : Finset ℕ), q.Prime := by
                intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hq
                · exact hprime_pf q hq₁_pf
                · rw [Finset.mem_singleton.mp hq]; exact hprime_pf q₂ hq₂_pf
              have hp2 := prod_two_primes hcard2 hpr
              rwa [Finset.prod_pair hq₁_ne_q₂] at hp2
            have hpow4 : 6 ^ 4 ≤ q₁ ^ 4 * q₂ ^ 4 := by
              rw [← mul_pow]; exact Nat.pow_le_pow_left hpair_prod 4
            have hm_ge_3k : 3 ^ k * 6 ^ 4 ≤ m := by
              calc 3 ^ k * 6 ^ 4
                  ≤ q₀ ^ m.factorization q₀ * (q₁ ^ 4 * q₂ ^ 4) := by
                    rw [he₀]
                    exact Nat.mul_le_mul (Nat.pow_le_pow_left hq₀3 k) hpow4
                _ ≤ q₀ ^ m.factorization q₀ * ∏ q ∈ S, q ^ m.factorization q :=
                    Nat.mul_le_mul_left _ hS_ge_pair
                _ = m := hm_split
            have h3k := eight_mul_pow3_ge k hk3
            have h8m : 8 * (2970 * 2 ^ k) ≤ 8 * m := by
              calc 8 * (2970 * 2 ^ k)
                  = 23760 * 2 ^ k := by ring
                _ ≤ (1296 * 27) * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
                _ = 1296 * (27 * 2 ^ k) := by ring
                _ ≤ 1296 * (8 * 3 ^ k) := Nat.mul_le_mul_left _ h3k
                _ = 8 * (3 ^ k * 6 ^ 4) := by ring
                _ ≤ 8 * m := Nat.mul_le_mul_left _ hm_ge_3k
            omega
        · -- Subcase B2: every `q ∈ T` has `2 * e q + 1 = 3`, so `T.card = 2`, `S.card = 3`, `m.primeFactors.card = 4`.
          have hT_eq3 : ∀ q ∈ T, 2 * m.factorization q + 1 = 3 := by
            intro q hq
            rcases dvd_9_values (hT_dvd q hq) (hT_ge3 q hq) with h3 | h9
            · exact h3
            · exact absurd ⟨q, hq, h9⟩ hB1
          have hT_card : T.card = 2 := prod_three_eq_9 hT_eq3 hT_prod
          have hS_card : S.card = 3 := by
            have hce : T.card + 1 = S.card := by dsimp [T]; exact Finset.card_erase_add_one hq₁
            omega
          have hpf_card : m.primeFactors.card = 4 := by
            have hce : S.card + 1 = m.primeFactors.card := by
              dsimp [S]; exact Finset.card_erase_add_one hq₀
            omega
          by_cases hq₀2 : q₀ = 2
          · have hS_not2 : 2 ∉ S := fun h => (Finset.mem_erase.mp h).1 hq₀2.symm
            have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hprime_pf q (Finset.mem_of_mem_erase hq)
            have hS_not7 : 7 ∉ S := fun h => hnot7 (Finset.mem_of_mem_erase h)
            have hS_not13 : 13 ∉ S := fun h => hnot13 (Finset.mem_of_mem_erase h)
            have hS_not17 : 17 ∉ S := fun h => hnot17 (Finset.mem_of_mem_erase h)
            have hS_prod_ge : 165 ≤ ∏ q ∈ S, q :=
              prod_three_odd_primes_avoid_7_13_17 hS_card hS_prime hS_not2 hS_not7 hS_not13 hS_not17
            have hS_pow_ge : (∏ q ∈ S, q) * q₁ ^ (m.factorization q₁ - 1) ≤ ∏ q ∈ S, q ^ m.factorization q :=
              prod_pow_erase_ge_prod_mul hq₁ (fun q hq => he_pos q (Finset.mem_of_mem_erase hq))
            have hq₁_ge3 : 3 ≤ q₁ := by
              have h2 := hge2_pf q₁ hq₁_pf
              have hne : q₁ ≠ 2 := fun h => hS_not2 (h ▸ hq₁)
              omega
            have hq₁_3 : 27 ≤ q₁ ^ (m.factorization q₁ - 1) := by
              rw [he₁]; exact Nat.pow_le_pow_left hq₁_ge3 3
            calc 2970 * 2 ^ k
                ≤ (165 * 27) * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
              _ = 2 ^ k * (165 * 27) := by ring
              _ ≤ q₀ ^ m.factorization q₀ * ((∏ q ∈ S, q) * q₁ ^ (m.factorization q₁ - 1)) := by
                  rw [he₀, hq₀2]
                  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hS_prod_ge hq₁_3)
              _ ≤ q₀ ^ m.factorization q₀ * ∏ q ∈ S, q ^ m.factorization q :=
                  Nat.mul_le_mul_left _ hS_pow_ge
              _ = m := hm_split
          · have hq₀3 : 3 ≤ q₀ := by have := hge2_pf q₀ hq₀; omega
            by_cases hq₁2 : q₁ = 2
            · set U := m.primeFactors.erase q₁
              have hU_card : U.card = 3 := by
                have hce : U.card + 1 = m.primeFactors.card := by
                  dsimp [U]; exact Finset.card_erase_add_one hq₁_pf
                omega
              have hU_not2 : 2 ∉ U := fun h => (Finset.mem_erase.mp h).1 hq₁2.symm
              have hU_prime : ∀ q ∈ U, q.Prime := fun q hq => hprime_pf q (Finset.mem_of_mem_erase hq)
              have hU_not7 : 7 ∉ U := fun h => hnot7 (Finset.mem_of_mem_erase h)
              have hU_not13 : 13 ∉ U := fun h => hnot13 (Finset.mem_of_mem_erase h)
              have hU_not17 : 17 ∉ U := fun h => hnot17 (Finset.mem_of_mem_erase h)
              have hU_prod_ge : 165 ≤ ∏ q ∈ U, q :=
                prod_three_odd_primes_avoid_7_13_17 hU_card hU_prime hU_not2 hU_not7 hU_not13 hU_not17
              have hq₀_in_U : q₀ ∈ U :=
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq₁).1.symm, hq₀⟩
              have hU_pow_ge : (∏ q ∈ U, q) * q₀ ^ (m.factorization q₀ - 1) ≤ ∏ q ∈ U, q ^ m.factorization q :=
                prod_pow_erase_ge_prod_mul hq₀_in_U (fun q hq => he_pos q (Finset.mem_of_mem_erase hq))
              have hm_ge : 16 * (165 * 3 ^ (k - 1)) ≤ m := by
                have hm_u : q₁ ^ m.factorization q₁ * ∏ q ∈ U, q ^ m.factorization q = m := by
                  dsimp [U]
                  rw [Finset.mul_prod_erase m.primeFactors (fun q => q ^ m.factorization q) hq₁_pf, hm_prod]
                calc 16 * (165 * 3 ^ (k - 1))
                    ≤ q₁ ^ m.factorization q₁ * ((∏ q ∈ U, q) * q₀ ^ (m.factorization q₀ - 1)) := by
                      rw [he₁, hq₁2, he₀]
                      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hU_prod_ge (Nat.pow_le_pow_left hq₀3 (k - 1)))
                  _ ≤ q₁ ^ m.factorization q₁ * ∏ q ∈ U, q ^ m.factorization q :=
                      Nat.mul_le_mul_left _ hU_pow_ge
                  _ = m := hm_u
              have h3k := eight_mul_pow3_pred_ge k hk3
              have h8m : 8 * (2970 * 2 ^ k) ≤ 8 * m := by
                calc 8 * (2970 * 2 ^ k)
                    = 2640 * (9 * 2 ^ k) := by ring
                  _ ≤ 2640 * (8 * 3 ^ (k - 1)) := Nat.mul_le_mul_left _ h3k
                  _ = 8 * (16 * (165 * 3 ^ (k - 1))) := by ring
                  _ ≤ 8 * m := Nat.mul_le_mul_left _ hm_ge
              omega
            · -- Both `q₀ ≠ 2` and `q₁ ≠ 2`, so `q₀ ≥ 3`, `q₁ ≥ 3`, and `∏ q ∈ m.primeFactors, q ≥ 330`.
              have hq₁3 : 3 ≤ q₁ := by have := hge2_pf q₁ hq₁_pf; omega
              have hpf_prod_ge : 330 ≤ ∏ q ∈ m.primeFactors, q :=
                prod_four_primes_avoid_7_13_17 hpf_card hprime_pf hnot7 hnot13 hnot17
              -- Split `m.primeFactors` at `q₀` and `q₁`:
              have hsplit2 :
                  (∏ q ∈ m.primeFactors, q) * q₀ ^ (k - 1) * q₁ ^ 3 ≤ m := by
                have hpf1 : (∏ q ∈ m.primeFactors, q) = q₀ * (q₁ * ∏ q ∈ T, q) := by
                  rw [← Finset.mul_prod_erase m.primeFactors (fun q => q) hq₀]
                  congr 1
                  dsimp [T, S]; rw [Finset.mul_prod_erase (m.primeFactors.erase q₀) (fun q => q) hq₁]
                have hm1 : q₀ ^ k * (q₁ ^ 4 * ∏ q ∈ T, q ^ m.factorization q) = m := by
                  rw [← he₀, ← he₁]
                  calc q₀ ^ m.factorization q₀ * (q₁ ^ m.factorization q₁ * ∏ q ∈ T, q ^ m.factorization q)
                      = q₀ ^ m.factorization q₀ * ∏ q ∈ S, q ^ m.factorization q := by
                          congr 1; dsimp [T]
                          exact Finset.mul_prod_erase S (fun q => q ^ m.factorization q) hq₁
                    _ = m := hm_split
                have hT_pow : ∏ q ∈ T, q ≤ ∏ q ∈ T, q ^ m.factorization q :=
                  prod_pow_ge_prod fun q hq =>
                    he_pos q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
                have hq₀_k : q₀ * q₀ ^ (k - 1) = q₀ ^ k := by
                  conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
                have hq₁_4 : q₁ * q₁ ^ 3 = q₁ ^ 4 := by ring
                calc (∏ q ∈ m.primeFactors, q) * q₀ ^ (k - 1) * q₁ ^ 3
                    = q₀ * (q₁ * ∏ q ∈ T, q) * q₀ ^ (k - 1) * q₁ ^ 3 := by rw [hpf1]
                  _ = (q₀ * q₀ ^ (k - 1)) * ((q₁ * q₁ ^ 3) * ∏ q ∈ T, q) := by ring
                  _ = q₀ ^ k * (q₁ ^ 4 * ∏ q ∈ T, q) := by rw [hq₀_k, hq₁_4]
                  _ ≤ q₀ ^ k * (q₁ ^ 4 * ∏ q ∈ T, q ^ m.factorization q) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT_pow)
                  _ = m := hm1
              have hm_ge : 8910 * 3 ^ (k - 1) ≤ m := by
                calc 8910 * 3 ^ (k - 1)
                    = 330 * 3 ^ (k - 1) * 27 := by ring
                  _ ≤ (∏ q ∈ m.primeFactors, q) * q₀ ^ (k - 1) * q₁ ^ 3 :=
                      Nat.mul_le_mul (Nat.mul_le_mul hpf_prod_ge (Nat.pow_le_pow_left hq₀3 (k - 1)))
                        (Nat.pow_le_pow_left hq₁3 3)
                  _ ≤ m := hsplit2
              have h3k := eight_mul_pow3_pred_ge k hk3
              have h8m : 8 * (2970 * 2 ^ k) ≤ 8 * m := by
                calc 8 * (2970 * 2 ^ k)
                    = 2640 * (9 * 2 ^ k) := by ring
                  _ ≤ 2640 * (8 * 3 ^ (k - 1)) := Nat.mul_le_mul_left _ h3k
                  _ = (2640 * 8) * 3 ^ (k - 1) := by ring
                  _ ≤ (8 * 8910) * 3 ^ (k - 1) := Nat.mul_le_mul_right _ (by norm_num)
                  _ = 8 * (8910 * 3 ^ (k - 1)) := by ring
                  _ ≤ 8 * m := Nat.mul_le_mul_left _ hm_ge
              omega
      · -- Subcase C: every `q ∈ S` has `2 * e q + 1 = 3`, so `S.card = 4`, `m.primeFactors.card = 5`.
        have hS_eq3 : ∀ q ∈ S, 2 * m.factorization q + 1 = 3 := by
          intro q hq
          rcases dvd_81_values (hS_dvd q hq) (hS_ge3 q hq) with h3 | h9 | h27 | h81
          · exact h3
          · exact absurd ⟨q, hq, h9⟩ hB
          · exact absurd (le_of_eq h27.symm) (not_le_of_gt (hA q hq))
          · exact absurd (by omega) (not_le_of_gt (hA q hq))
        have hS_card : S.card = 4 := prod_three_eq_81 hS_eq3 hS_prod
        have hpf_card : m.primeFactors.card = 5 := by
          have hce : S.card + 1 = m.primeFactors.card := by
            dsimp [S]; exact Finset.card_erase_add_one hq₀
          omega
        have hpf_prod_ge : 6270 ≤ ∏ q ∈ m.primeFactors, q :=
          prod_five_primes_avoid_7_13_17 hpf_card hprime_pf hnot7 hnot13 hnot17
        have hpow_ge : (∏ q ∈ m.primeFactors, q) * q₀ ^ (m.factorization q₀ - 1) ≤ m :=
          (prod_pow_erase_ge_prod_mul hq₀ he_pos).trans hm_prod.le
        have h2pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        calc 2970 * 2 ^ k
            ≤ 3135 * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
          _ = 6270 * 2 ^ (k - 1) := by rw [h2pow]; ring
          _ ≤ (∏ q ∈ m.primeFactors, q) * q₀ ^ (m.factorization q₀ - 1) := by
              rw [he₀]
              exact Nat.mul_le_mul hpf_prod_ge (Nat.pow_le_pow_left (hge2_pf q₀ hq₀) (k - 1))
          _ ≤ m := hpow_ge
  · -- Case `c₀ = 3`: `e q₀ = 3 * k + 1`, `∏ q ∈ S, (2 * e q + 1) = 27`.
    have he₀ : m.factorization q₀ = 3 * k + 1 := by omega
    have hS_prod : ∏ q ∈ S, (2 * m.factorization q + 1) = 27 := by
      have : 3 * ∏ q ∈ S, (2 * m.factorization q + 1) = 3 * 27 := by
        simpa using hc₀_prod
      exact Nat.mul_left_cancel (by decide) this
    by_cases hq₀2 : q₀ = 2
    · have hS_dvd : ∀ q ∈ S, (2 * m.factorization q + 1) ∣ 27 := fun q hq =>
        Finset.dvd_prod_of_mem _ hq |>.trans (by rw [hS_prod])
      have hS_ge3 : ∀ q ∈ S, 3 ≤ 2 * m.factorization q + 1 := fun q hq => by
        have := he_pos q (Finset.mem_of_mem_erase hq); omega
      have hS_pow_ge81 : 81 ≤ ∏ q ∈ S, q ^ m.factorization q := by
        by_cases hex9 : ∃ q₁ ∈ S, 9 ≤ 2 * m.factorization q₁ + 1
        · obtain ⟨q₁, hq₁, hge9⟩ := hex9
          have he₁ : 4 ≤ m.factorization q₁ := by omega
          have hq₁_ne2 : q₁ ≠ 2 := fun h => (Finset.mem_erase.mp hq₁).1 (by rw [hq₀2, h])
          have hq₁_ge3 : 3 ≤ q₁ := by have := hge2_pf q₁ (Finset.mem_of_mem_erase hq₁); omega
          calc 81 = 3 ^ 4 := by norm_num
            _ ≤ q₁ ^ m.factorization q₁ :=
                (Nat.pow_le_pow_left hq₁_ge3 4).trans (Nat.pow_le_pow_right (by omega) he₁)
            _ ≤ ∏ q ∈ S, q ^ m.factorization q :=
                Finset.single_le_prod
                  (fun q hq => Nat.one_le_pow _ _
                    (Nat.Prime.pos (hprime_pf q (Finset.mem_of_mem_erase hq))))
                  hq₁
        · push Not at hex9
          have hS_eq3 : ∀ q ∈ S, 2 * m.factorization q + 1 = 3 := by
            intro q hq
            rcases dvd_27_values (hS_dvd q hq) (hS_ge3 q hq) with h3 | h9 | h27
            · exact h3
            · exact absurd (by omega) (not_le_of_gt (hex9 q hq))
            · exact absurd (by omega) (not_le_of_gt (hex9 q hq))
          have hS_card : S.card = 3 := prod_three_eq_27 hS_eq3 hS_prod
          have hS_not2 : 2 ∉ S := fun h => (Finset.mem_erase.mp h).1 hq₀2.symm
          have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hprime_pf q (Finset.mem_of_mem_erase hq)
          have hS_105 : 105 ≤ ∏ q ∈ S, q := prod_three_odd_primes hS_card hS_prime hS_not2
          have hS_pow : ∏ q ∈ S, q ≤ ∏ q ∈ S, q ^ m.factorization q :=
            prod_pow_ge_prod fun q hq => he_pos q (Finset.mem_of_mem_erase hq)
          omega
      have h2_3k1 := pow2_3k1_ge k hk3
      calc 2970 * 2 ^ k
          ≤ (81 * 128) * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
        _ = 81 * (128 * 2 ^ k) := by ring
        _ ≤ 81 * 2 ^ (3 * k + 1) := Nat.mul_le_mul_left _ h2_3k1
        _ = q₀ ^ m.factorization q₀ * 81 := by rw [he₀, hq₀2, mul_comm]
        _ ≤ q₀ ^ m.factorization q₀ * ∏ q ∈ S, q ^ m.factorization q :=
            Nat.mul_le_mul_left _ hS_pow_ge81
        _ = m := hm_split
    · have hq₀3 : 3 ≤ q₀ := by have := hge2_pf q₀ hq₀; omega
      have hS_ge1 : 1 ≤ ∏ q ∈ S, q ^ m.factorization q :=
        Finset.one_le_prod fun q hq =>
          Nat.one_le_pow _ _ (Nat.Prime.pos (hprime_pf q (Finset.mem_of_mem_erase hq)))
      have h3k1 := pow3_mul3_add1_ge k hk3
      calc 2970 * 2 ^ k
          ≤ 7381 * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 3 ^ (3 * k + 1) := h3k1
        _ ≤ q₀ ^ m.factorization q₀ := by rw [he₀]; exact Nat.pow_le_pow_left hq₀3 _
        _ ≤ q₀ ^ m.factorization q₀ * ∏ q ∈ S, q ^ m.factorization q := Nat.le_mul_of_pos_right _ hS_ge1
        _ = m := hm_split
  · -- Case `9 ≤ c₀`: `e q₀ ≥ 9 * k + 4`, so `m ≥ 2 ^ (9 * k + 4) ≥ 2 ^ 28 * 2 ^ k ≥ 2970 * 2 ^ k`.
    have he₀ : 9 * k + 4 ≤ m.factorization q₀ := by
      have h1 : 9 * (2 * k + 1) ≤ (2 * k + 1) * c₀ := by
        calc 9 * (2 * k + 1) ≤ c₀ * (2 * k + 1) := Nat.mul_le_mul_right _ hc₀9
          _ = (2 * k + 1) * c₀ := by ring
      rw [← hp_eq, ← hc₀] at h1
      omega
    have hS_ge1 : 1 ≤ ∏ q ∈ S, q ^ m.factorization q :=
      Finset.one_le_prod fun q hq =>
        Nat.one_le_pow _ _ (Nat.Prime.pos (hprime_pf q (Finset.mem_of_mem_erase hq)))
    have h2_9k4 := pow2_9k4_ge k hk3
    calc 2970 * 2 ^ k
        ≤ 2 ^ 28 * 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ (9 * k + 4) := h2_9k4
      _ ≤ q₀ ^ m.factorization q₀ :=
          (Nat.pow_le_pow_left (hge2_pf q₀ hq₀) (9 * k + 4)).trans
            (Nat.pow_le_pow_right (Nat.Prime.pos (hprime_pf q₀ hq₀)) he₀)
      _ ≤ q₀ ^ m.factorization q₀ * ∏ q ∈ S, q ^ m.factorization q := Nat.le_mul_of_pos_right _ hS_ge1
      _ = m := hm_split

end LowerBound

section MainTheorems

open Classical

lemma witness_lt_conj_family {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (17 * witnessM p) ^ 2 < a399993_conj_rhs ((81 * p + 1) / 2) (by omega) := by
  have hn : 1 ≤ (81 * p + 1) / 2 := by omega
  have hconj_spec : IsConjM ((81 * p + 1) / 2) (conjM ((81 * p + 1) / 2) hn) :=
    Nat.find_spec (exists_conj_m ((81 * p + 1) / 2) hn)
  have hlb : 2970 * 2 ^ ((p - 1) / 2) ≤ conjM ((81 * p + 1) / 2) hn :=
    conjM_lower_bound_family hp hp7 hconj_spec
  have hw_eq : 17 * witnessM p = 36465 * 2 ^ ((p - 1) / 2) := by
    unfold witnessM; ring
  have h2pow : 0 < 2 ^ ((p - 1) / 2) := by positivity
  have hlt_root : 17 * witnessM p < 13 * conjM ((81 * p + 1) / 2) hn := by
    calc 17 * witnessM p
        = 36465 * 2 ^ ((p - 1) / 2) := hw_eq
      _ < 38610 * 2 ^ ((p - 1) / 2) := by nlinarith
      _ = 13 * (2970 * 2 ^ ((p - 1) / 2)) := by ring
      _ ≤ 13 * conjM ((81 * p + 1) / 2) hn := Nat.mul_le_mul_left 13 hlb
  have hsq_lt : (17 * witnessM p) ^ 2 < (13 * conjM ((81 * p + 1) / 2) hn) ^ 2 :=
    Nat.pow_lt_pow_left hlt_root (by decide)
  simpa [a399993_conj_rhs, mul_pow] using hsq_lt

/-- Every prime `p ≥ 7` gives a counterexample `n = (81 * p + 1) / 2` to the A399993 conjecture. -/
theorem a399993_counterexample_family {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    a399993 ((81 * p + 1) / 2) (by omega) < a399993_conj_rhs ((81 * p + 1) / 2) (by omega) := by
  have hn : 1 ≤ (81 * p + 1) / 2 := by omega
  have ha_le : a399993 ((81 * p + 1) / 2) hn ≤ (17 * witnessM p) ^ 2 :=
    Nat.find_min' (exists_valid_middle_square ((81 * p + 1) / 2) hn) (witness_family_valid hp hp7)
  exact lt_of_le_of_lt ha_le (witness_lt_conj_family hp hp7)

/-- Exact computation of `conjM 284 = 23760 = 2^4 * 3^3 * 5 * 11`. -/
theorem a399993_conjM_284 : conjM 284 (by norm_num) = 23760 := by
  have hspec : IsConjM 284 23760 := by
    refine ⟨by norm_num, by decide, ?_⟩
    have hfact : (23760 ^ 2 : ℕ) = 2 ^ 8 * 3 ^ 6 * 5 ^ 2 * 11 ^ 2 := by norm_num
    rw [hfact]
    have c1 : (2 ^ 8 : ℕ).Coprime (3 ^ 6) := by decide
    have c2 : (2 ^ 8 * 3 ^ 6 : ℕ).Coprime (5 ^ 2) := by decide
    have c3 : (2 ^ 8 * 3 ^ 6 * 5 ^ 2 : ℕ).Coprime (11 ^ 2) := by decide
    rw [c3.card_divisors_mul, c2.card_divisors_mul, c1.card_divisors_mul,
        card_divisors_prime_pow Nat.prime_two 8,
        card_divisors_prime_pow (by decide) 6,
        card_divisors_prime_pow (by decide) 2,
        card_divisors_prime_pow (by decide) 2]
  have hmin : conjM 284 (by norm_num) ≤ 23760 :=
    Nat.find_min' (exists_conj_m 284 (by norm_num)) hspec
  have hlb : 23760 ≤ conjM 284 (by norm_num) := by
    have h7 : (7 : ℕ).Prime := by decide
    have h : 2970 * 2 ^ ((7 - 1) / 2) ≤ conjM 284 (by norm_num) :=
      conjM_lower_bound_family h7 (by decide)
        (Nat.find_spec (exists_conj_m 284 (by norm_num)))
    have h2 : 23760 = 2970 * 2 ^ ((7 - 1) / 2) := by norm_num
    exact h2.le.trans h
  omega

/-- Concrete counterexample at `n = 284`:
`a(284) ≤ 291720^2 < 308880^2 = 169 * conjM(284)^2`. -/
theorem a399993_counterexample_284 :
    a399993 284 (by norm_num) ≤ 291720 ^ 2 ∧
    (291720 ^ 2 : ℕ) < 308880 ^ 2 ∧
    a399993_conj_rhs 284 (by norm_num) = 308880 ^ 2 := by
  have h7 : (7 : ℕ).Prime := by decide
  have hw := witness_family_valid h7 (by decide)
  have hw_eval : (81 * 7 + 1) / 2 = 284 := by norm_num
  have hw_sq : (17 * witnessM 7) ^ 2 = 291720 ^ 2 := by
    unfold witnessM; norm_num
  rw [hw_eval, hw_sq] at hw
  refine ⟨Nat.find_min' (exists_valid_middle_square 284 (by norm_num)) hw, by norm_num, ?_⟩
  unfold a399993_conj_rhs
  rw [a399993_conjM_284]
  norm_num

/-- The OEIS A399993 conjecture is false. -/
theorem a399993_conjecture_false :
    ¬ (∀ n (hn : 1 ≤ n), a399993 n hn = a399993_conj_rhs n hn) := by
  intro h
  have h284 := a399993_counterexample_284
  have heq := h 284 (by norm_num)
  omega

/-- There are infinitely many counterexamples `n` with `a(n) < 169 * m_0(n)^2`. -/
theorem a399993_infinitely_many_counterexamples :
    Set.Infinite {n : ℕ | ∃ hn : 1 ≤ n, a399993 n hn < a399993_conj_rhs n hn} := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max 7 (N + 1))
  have hp7 : 7 ≤ p := le_trans (le_max_left 7 (N + 1)) hp_ge
  have hpN : N + 1 ≤ p := le_trans (le_max_right 7 (N + 1)) hp_ge
  refine ⟨(81 * p + 1) / 2, ⟨by omega, a399993_counterexample_family hp hp7⟩, by omega⟩

end MainTheorems

#print axioms a399993_counterexample_family
#print axioms a399993_conjM_284
#print axioms a399993_counterexample_284
#print axioms a399993_conjecture_false
#print axioms a399993_infinitely_many_counterexamples
