import OMAReductions.R_TwinPrimes_twin_primes_R2
import Mathlib

-- Credit: @ZJU-LAPUTA
-- Separate the sieve bound on each shell from the numerical angular integral.
open Filter Finset Real
open scoped BigOperators

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R2

def H1 : Prop :=
  let mass (X : ℕ) := ∑ p ∈ (Icc 32 X).filter (fun p =>
    p.Prime ∧ (∀ q ∈ (p+2).primeFactorsList, p<q^10) ∧
    (p+2).primeFactorsList.length=3 ∧
    ((p+2).primeFactorsList.filter (fun q => decide (q^5≤p^2))).length=1),
    (log (p:ℝ)/(p:ℝ))*(1/2:ℝ)
  let boundary (n : ℕ) := (2:ℕ)^(2^n)
  let I := ∫ s in (1/10:ℝ)..(1/5:ℝ), log ((3-5*s)/2)/(s*(1-s))
  let K := (4*(6603/10000:ℝ)/(541/1000)+1/1000)/2
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    mass (boundary (n+1))-mass (boundary n) ≤ (K*I+ε)*log 2

def H2 : Prop :=
  (∫ s in (1/10:ℝ)..(1/5:ℝ), log ((3-5*s)/2)/(s*(1-s))) ≤ 677419051/6616209600

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  intro hShell hIntegral
  let mass (X : ℕ) := ∑ p ∈ (Icc 32 X).filter (fun p =>
    p.Prime ∧ (∀ q ∈ (p+2).primeFactorsList, p<q^10) ∧
    (p+2).primeFactorsList.length=3 ∧
    ((p+2).primeFactorsList.filter (fun q => decide (q^5≤p^2))).length=1),
    (log (p:ℝ)/(p:ℝ))*(1/2:ℝ)
  let boundary (n : ℕ) := (2:ℕ)^(2^n)
  let I := ∫ s in (1/10:ℝ)..(1/5:ℝ), log ((3-5*s)/2)/(s*(1-s))
  let A : ℝ := 677419051/6616209600
  let K := (4*(6603/10000:ℝ)/(541/1000)+1/1000)/2
  let κ : ℝ := 24999/100000
  have hK : 0≤K := by norm_num [K]
  have hκ : 0≤κ := by norm_num [κ]
  have hgap : 0<(1/4:ℝ)-κ := by norm_num [κ]
  have hstep := hShell (κ-K*A) (by norm_num [κ,K,A])
  have hcoeff : K*I+(κ-K*A)≤κ := by
    change I≤A at hIntegral
    linarith only [mul_le_mul_of_nonneg_left hIntegral hK]
  have hlog : 0<log (2:ℝ) := log_pos (by norm_num)
  have hs : ∀ᶠ n : ℕ in atTop, mass (boundary (n+1))-mass (boundary n)≤κ*log 2 :=
    hstep.mono (fun n hn => hn.trans (mul_le_mul_of_nonneg_right hcoeff hlog.le))
  have hmono : Monotone mass := by
    intro X Y hXY
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter,mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1,hp.1.2.trans hXY⟩,hp.2⟩
    · intro p hp _
      have h32 := (mem_Icc.mp (mem_filter.mp hp).1).1
      have h1 : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
      exact mul_nonneg (div_nonneg (log_nonneg h1) (by positivity)) (by norm_num)
  have hbmono : Monotone boundary := fun i j h => Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.pow_le_pow_right (by decide : 0<2) h)
  have hbracket {X : ℕ} (hX : 2≤X) : ∃ n, boundary n≤X ∧ X<boundary (n+1) := by
    obtain ⟨k,hk,hx⟩ := exists_nat_pow_near (show 1≤X by omega) (by decide : 1<(2:ℕ))
    have hk1 : 1≤k := by
      by_contra! h
      have : k=0 := by omega
      subst k
      simp at hx
      omega
    obtain ⟨n,hn,hk'⟩ := exists_nat_pow_near hk1 (by decide : 1<(2:ℕ))
    exact ⟨n,(Nat.pow_le_pow_right (by decide : 0<2) hn).trans hk,
      hx.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega))⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  let d := κ*log 2
  have hd : 0≤d := mul_nonneg hκ hlog.le
  have accum (n : ℕ) (hn : N≤n) : mass (boundary n) ≤ mass (boundary N)+(n:ℝ)*d := by
    induction n, hn using Nat.le_induction with
    | base => simpa using mul_nonneg (Nat.cast_nonneg N) hd
    | succ k hk ih =>
      have hh : mass (boundary (k+1))-mass (boundary k)≤d := hN k hk
      push_cast
      linarith
  let C := mass (boundary N)+κ*(log 2-log (log 2))
  have hlim : Tendsto (fun X : ℕ => log (log (X:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  change ∀ᶠ X : ℕ in atTop, mass X≤(1/4:ℝ)*log (log (X:ℝ))
  filter_upwards [eventually_ge_atTop (boundary N),eventually_ge_atTop (2:ℕ),
    hlim.eventually_ge_atTop (C/(1/4-κ))] with X hNX hX hC
  obtain ⟨n,hlo,hhi⟩ := hbracket hX
  have hNk : N≤n+1 := by
    by_contra! hn
    exact (not_le_of_gt hhi) ((hbmono hn.le).trans hNX)
  have hb2 : 2≤boundary n := hbmono (Nat.zero_le n)
  have hb1 : 1<(boundary n:ℝ) := by exact_mod_cast (show 1<boundary n by omega)
  have hl := log_le_log (log_pos hb1) (log_le_log (by positivity : 0<(boundary n:ℝ))
    (by exact_mod_cast hlo : (boundary n:ℝ)≤(X:ℝ)))
  have hb : log (log (boundary n:ℝ))=(n:ℝ)*log 2+log (log 2) := by
    simp only [boundary,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    rw [log_mul (by positivity) hlog.ne',log_pow]
  rw [hb] at hl
  have hmass := (hmono hhi.le).trans (accum (n+1) hNk)
  have hC' : C≤(1/4-κ)*log (log (X:ℝ)) := by
    simpa only [mul_comm] using (div_le_iff₀ hgap).mp hC
  calc
    mass X ≤ mass (boundary N)+((n+1:ℕ):ℝ)*d := hmass
    _ = κ*((n:ℝ)*log 2+log (log 2))+C := by dsimp [d,C]; push_cast; ring
    _ ≤ κ*log (log (X:ℝ))+C := add_le_add (mul_le_mul_of_nonneg_left hl hκ) le_rfl
    _ ≤ κ*log (log (X:ℝ))+(1/4-κ)*log (log (X:ℝ)) := add_le_add le_rfl hC'
    _ = _ := by ring

end OMA.R_TwinPrimes_twin_primes_R2_H2_R2
