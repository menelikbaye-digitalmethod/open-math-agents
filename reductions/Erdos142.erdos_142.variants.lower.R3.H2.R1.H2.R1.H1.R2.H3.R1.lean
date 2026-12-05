import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2
import Mathlib

/-! A dyadic extremal estimate for lengths at least five gives the interval
and cyclic consequences used in @DPS0340's Gowers reduction. OpenAI supplied
the quantitative estimate. Thomas Fredrickson with Codex supplied this transfer. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1
open Erdos142 Filter Real OMA.R_Erdos142_erdos_142_variants_lower_R3

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    let M : ℕ := 2^n
    (r k M : ℝ) ≤ ((M : ℝ)/2) * exp (-c * (log (log M))^A)

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (E : Finset (ZMod q)),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q)*d ∈ E) →
    E.card ≤ r 5 q

lemma lift_dyadic (h : H1) (k : ℕ) (hk : 5 ≤ k) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N:ℝ) * exp (-c * (log (log N))^A) := by
  obtain ⟨A,c,hA,hc,ev⟩ := h k hk
  obtain ⟨s,hs⟩ := eventually_atTop.mp ev
  refine ⟨A,c,hA,hc,?_⟩
  have logs := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
  filter_upwards [eventually_ge_atTop (2^s : ℕ),logs] with N hN hlog
  change 1 ≤ log (N:ℝ) at hlog
  have hn : 0 < N := (pow_pos (by decide : 0 < 2) s).trans_le hN
  let t := (Nat.log 2 N).succ
  let M : ℕ := 2^t
  have hle : N ≤ M := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  have hsmall : M ≤ 2*N := by
    dsimp only [M,t]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  have ht : s ≤ t := by
    by_contra! hbad
    have hh : M < 2^s := Nat.pow_lt_pow_right (by decide : 1<2) hbad
    omega
  have rle := r_mono (by omega : 1<k) hle
  have lelog := log_le_log (by exact_mod_cast hn : (0:ℝ)<N) (by exact_mod_cast hle : (N:ℝ)≤M)
  have hlogpos : (0:ℝ) < log N := by linarith
  have hpow := rpow_le_rpow (log_nonneg hlog) (log_le_log hlogpos lelog) (by linarith : 0≤A)
  calc
    (r k N:ℝ) ≤ r k M := by exact_mod_cast rle
    _ ≤ ((M:ℝ)/2)*exp (-c*(log (log M))^A) := hs t ht
    _ ≤ (N:ℝ)*exp (-c*(log (log N))^A) := by
      apply mul_le_mul
      · have hm : (M:ℝ) ≤ 2*N := by exact_mod_cast hsmall
        linarith
      · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (by linarith))
      · positivity
      · positivity

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2.H3 := by
  classical
  intro dyadic cyclic
  constructor
  · obtain ⟨A,c,hA,hc,ev⟩ := lift_dyadic dyadic 5 (by decide)
    refine ⟨A,c,hA,hc,?_⟩
    filter_upwards [ev] with q hq
    intro hp E α f dense spectrum
    by_contra hfree
    have h := cyclic q E hfree
    exact (not_lt_of_ge ((by exact_mod_cast h : (E.card:ℝ)≤r 5 q).trans hq)) dense
  · intro k hk
    obtain ⟨A,c,hA,hc,ev⟩ := lift_dyadic dyadic k hk
    refine ⟨A,c,hA,hc,?_⟩
    filter_upwards [ev] with N bound
    intro S sub dense
    by_contra hfree
    have h := card_le_r sub ((apFree_iff (by omega : 1<k)).mpr hfree)
    exact (not_lt_of_ge ((by exact_mod_cast h : (S.card:ℝ)≤r k N).trans bound)) dense

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1
