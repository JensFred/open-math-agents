import OMAStatements.S_oeis_a016054
import Mathlib

open Filter Topology OMA.S_oeis_a016054

namespace OMA.A016054Draft

private lemma nonprime_base_four {p v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hv : (v : ℤ) = repunit 4 p) : ¬ v.Prime := by
  let u : ℕ := 2 ^ p
  let d : ℕ := (u + 1) / 3
  obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two hp hp2
  have hbase : 2 ^ 2 ≡ 1 [MOD 3] := by decide
  have huMod : u % 3 = 2 := by
    have h := (hbase.pow k).mul (Nat.ModEq.refl (n := 3) 2)
    change (2 ^ 2) ^ k * 2 % 3 = (1 ^ k * 2) % 3 at h
    simpa [u, hk, pow_add, pow_mul] using h
  have hdiv : 3 ∣ u + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hdeq : d * 3 = u + 1 := Nat.div_mul_cancel hdiv
  have hp3 : 3 ≤ p := by have h := hp.two_le; omega
  have hu8 : 8 ≤ u := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hp3
  have hleft : u - 1 ≠ 1 := by omega
  have hright : d ≠ 1 := by omega
  have hfour : (4 : ℤ) ^ p = (u : ℤ) ^ 2 := by
    calc
      (4 : ℤ) ^ p = ((2 : ℤ) * 2) ^ p := by norm_num
      _ = ((2 : ℤ) ^ p) ^ 2 := by rw [mul_pow, pow_two]
      _ = (u : ℤ) ^ 2 := by simp [u]
  have hdeqZ : (d : ℤ) * 3 = (u : ℤ) + 1 := by exact_mod_cast hdeq
  have hsubZ : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  have hfactor : (4 : ℤ) ^ p - 1 = (((u - 1) * d : ℕ) : ℤ) * 3 := by
    rw [hfour, Nat.cast_mul, hsubZ]
    calc
      _ = ((u : ℤ) - 1) * ((u : ℤ) + 1) := by ring
      _ = _ := by rw [← hdeqZ]; ring
  have hrep : repunit 4 p = (((u - 1) * d : ℕ) : ℤ) := by
    unfold repunit
    rw [hfactor]
    exact Int.mul_ediv_cancel _ (by decide : (3 : ℤ) ≠ 0)
  have hvNat : v = (u - 1) * d := by exact_mod_cast hv.trans hrep
  rw [hvNat]
  exact Nat.not_prime_mul hleft hright

private lemma base_four_primes : primeValues 4 = ({5} : Set ℕ) := by
  ext v
  constructor
  · rintro ⟨hv, p, hp, _, heq⟩
    by_cases hp2 : p = 2
    · subst p
      have hfive : repunit 4 2 = 5 := by decide
      exact Set.mem_singleton_iff.mpr (by exact_mod_cast heq.trans hfive)
    · exact (nonprime_base_four hp hp2 heq hv).elim
  · intro hv
    have heq := Set.mem_singleton_iff.mp hv
    subst v
    exact ⟨by decide, 2, by decide, Or.inl (by decide), by decide⟩

private lemma base_four_count {x : ℝ} (hx : 5 ≤ x) : primeCount 4 x = 1 := by
  unfold primeCount
  rw [base_four_primes]
  have hset : ({5} : Set ℕ) ∩ {v : ℕ | (v : ℝ) ≤ x} = {5} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · exact And.left
    · intro h
      subst v
      exact ⟨rfl, hx⟩
  rw [hset, Set.ncard_singleton]

theorem main_disproof : ¬ (type_of% @OMA.S_oeis_a016054.main) := by
  intro claim
  have hnonempty : (primeValues 4).Nonempty := by
    rw [base_four_primes]
    exact ⟨5, rfl⟩
  have hclaim := claim 4 (by decide) hnonempty
  have hlog : Tendsto (Real.logb 4) atTop atTop := Real.tendsto_logb_atTop (by norm_num)
  have hzero : Tendsto
      (fun x : ℝ => (primeCount 4 x : ℝ) / Real.logb 4 (Real.logb 4 x)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (hlog.comp hlog)).congr' ?_
    filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx
    simp [Function.comp_def, base_four_count hx, one_div]
  have heq := tendsto_nhds_unique hzero hclaim
  exact (Real.exp_pos Real.eulerMascheroniConstant).ne' heq.symm

end OMA.A016054Draft

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a016054.main) :=
  OMA.A016054Draft.main_disproof
