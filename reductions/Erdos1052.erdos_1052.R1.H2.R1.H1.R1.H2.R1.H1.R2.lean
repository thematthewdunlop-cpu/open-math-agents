import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

-- An alternative reduction for the unitary perfect number branch with 5^2
-- as its sole repeated odd prime power. The cutoff separates a finite
-- integer computation from the inequality for all primes beyond it.
-- The path bound is suggested by @aroth01's PR #35099. The allowance here
-- is two factors of 5 and the cutoffs do not require a residue class of a.
-- Research notes #188457 and #188532 give the search and replay code.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R2

/-- Finite separation. Below the target weight, an integer cutoff witnesses
a sufficient gap. The explicit upper limit makes the prefix search finite. -/
def H1 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 5 ∉ P →
    (∃ t : ℕ, 26 * (∏ p ∈ P, (p + 1)) ∣ 2 ^ t * 25 * (∏ p ∈ P, p)) →
    26 * (∏ p ∈ P, (p + 1)) < 50 * (∏ p ∈ P, p) →
    ∃ N : ℕ, 5 ≤ N ∧ N ≤ 1000000000000000 ∧
      let X := P.filter (fun p => p < N)
      let k := X.card + 2
      (2 ^ 64 + 1) * 26 * (∏ p ∈ X, (p + 1)) * (N + 1) ^ (k + 1) <
        2 ^ 64 * 50 * (∏ p ∈ X, p) * (N - 1) ^ k * (N - 3)

/-- Tail estimate. A certified prefix gap bounds the weight of the whole set.
The exponent allows one path for each prefix prime and two further 5-sources. -/
def H2 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 5 ∉ P →
    (∃ t : ℕ, 26 * (∏ p ∈ P, (p + 1)) ∣ 2 ^ t * 25 * (∏ p ∈ P, p)) →
    ∀ N : ℕ, 5 ≤ N →
      (let X := P.filter (fun p => p < N)
       let k := X.card + 2
       (2 ^ 64 + 1) * 26 * (∏ p ∈ X, (p + 1)) * (N + 1) ^ (k + 1) <
        2 ^ 64 * 50 * (∏ p ∈ X, p) * (N - 1) ^ k * (N - 3)) →
      (2 ^ 64 + 1) * (26 * (∏ p ∈ P, (p + 1))) <
        2 ^ 64 * (50 * (∏ p ∈ P, p))

theorem seed_gap {m c u v : Nat} (hc : c ≤ m) (hu : 0 < u)
    (h : (m+1)*u=m*v) : u<v ∧ c*v ≤ (c+1)*u := by
  rw [Nat.add_mul, Nat.one_mul] at h
  have huv : u < v := by
    apply Nat.lt_of_not_ge
    intro hle
    have hv : v ≤ u := by omega
    have := Nat.mul_le_mul_left m hv
    omega
  refine ⟨huv, ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt huv)
  rw [hd, Nat.mul_add] at h
  rw [hd, Nat.mul_add, Nat.add_mul, Nat.one_mul]
  have := Nat.mul_le_mul_right d hc
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hfinite htail
  refine ⟨63, fun n h hS he _ _ _ _ _ => ?_⟩
  by_contra! hm
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5P : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    fun hf => (Finset.mem_filter.mp hf).2 (Finset.mem_singleton_self 5)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P
  generalize padicValNat 2 n = m at E hm
  have hdiv : ∃ t : ℕ, 26 * (∏ p ∈ P, (p+1)) ∣ 2^t * 25 * (∏ p ∈ P, p) := by
    refine ⟨m+1, 2^m+1, ?_⟩
    convert E.symm using 1 <;> ring
  have hbal : (2^m+1)*(26*(∏ p ∈ P, (p+1))) = 2^m*(50*(∏ p ∈ P, p)) := by
    rw [pow_succ (2 : ℕ) m] at E
    convert E using 1 <;> ring
  have hu : 0 < 26 * (∏ p ∈ P, (p+1)) := by
    exact Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  obtain ⟨hbelow, hreverse⟩ := seed_gap (c := 2^64)
    (Nat.pow_le_pow_right (by decide) (show 64 ≤ m by omega)) hu hbal
  obtain ⟨N, hN, _, hcut⟩ := hfinite P hP h5P hdiv hbelow
  exact (Nat.not_lt_of_ge hreverse) (htail P hP h5P hdiv N hN hcut)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R2
