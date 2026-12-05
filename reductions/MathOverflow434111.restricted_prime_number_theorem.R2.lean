import FormalConjectures.Mathoverflow.«434111»
import Mathlib

/-!
# Hitting indices for prime prefix sums

Split the restricted prime-count conjecture into lower and upper bounds on
the first occurrence of its kth prime sum.
-/

-- Credit: @joce

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2

open MathOverflow434111 Filter Topology Asymptotics

theorem count_succ (n : ℕ) :
    piRestricted (n+1) = piRestricted n + if (S (n+1)).Prime then 1 else 0 := by
  have hset : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hnot : n+1 ∉ (Finset.Icc 1 n).filter (fun k => (S k).Prime) := by
    simp
  unfold piRestricted
  rw [hset,Finset.filter_insert]
  split <;> simp [hnot]

theorem count_mono : Monotone piRestricted := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count_succ]
  omega

private lemma eventually_log_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact Real.log_pos (by exact_mod_cast hn)

private lemma eventually_model_ne : ∀ᶠ n : ℕ in atTop, (fun n : ℕ => (n:ℝ)/(2*Real.log (n:ℝ))) n ≠ 0 := by
  filter_upwards [eventually_gt_atTop (1:ℕ),eventually_log_pos] with n hn hlog
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (div_pos hn' (by positivity)).ne'

private lemma log_tendsto : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma log_at_one : Tendsto Real.log (𝓝 (1:ℝ)) (𝓝 0) := by
  have ht := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto
  simpa only [Real.log_one] using ht

private lemma eventually_hitModel_pos : ∀ᶠ k : ℕ in atTop, 0 < (fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) k := by
  filter_upwards [eventually_gt_atTop (1:ℕ),eventually_log_pos] with k hk hl
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  positivity

private lemma hitModel_succ_ratio :
    Tendsto (fun k : ℕ => (fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) (k+1)/(fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) k) atTop (𝓝 1) := by
  have hInv : Tendsto (fun k : ℕ => (1:ℝ)/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hFrac : Tendsto (fun k : ℕ => ((k:ℝ)+1)/(k:ℝ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun k : ℕ => 1 + (1:ℝ)/(k:ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hInv
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hlogFrac := log_at_one.comp hFrac
  have hDivLog := hlogFrac.div_atTop log_tendsto
  have hLog : Tendsto (fun k : ℕ => Real.log ((k:ℝ)+1)/Real.log (k:ℝ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun k : ℕ => 1 + Real.log (((k:ℝ)+1)/(k:ℝ))/Real.log (k:ℝ))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def,add_zero] using tendsto_const_nhds.add hDivLog
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ),eventually_log_pos] with k hk hl
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1 : 0 < (k:ℝ)+1 := by positivity
    rw [Real.log_div hk1.ne' hk'.ne']
    field_simp
    ring
  have hBoth := hFrac.mul hLog
  refine (show Tendsto _ atTop (𝓝 (1:ℝ)) by simpa only [one_mul] using hBoth).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),eventually_log_pos] with k hk hl
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  push_cast
  field_simp

private lemma count_tendsto (t : ℕ → ℕ)
    (ht : ∀ k n, t k ≤ n ↔ k ≤ piRestricted n) :
    Tendsto piRestricted atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hk := (ht k (t k)).mp le_rfl
  filter_upwards [eventually_ge_atTop (t k)] with m hm
  exact hk.trans (count_mono hm)

private lemma consecutive_hit_ratio (t : ℕ → ℕ)
    (ht : ∀ k n, t k ≤ n ↔ k ≤ piRestricted n)
    (h : (fun k => (t k:ℝ)) ~[atTop] (fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ))) :
    Tendsto (fun n : ℕ => (n:ℝ)/(fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) (piRestricted n)) atTop (𝓝 1) := by
  have hpi := count_tendsto t ht
  have hpos := hpi.eventually eventually_hitModel_pos
  have hlo := (isEquivalent_iff_tendsto_one (eventually_hitModel_pos.mono
    fun _ hp => hp.ne')).mp h
  have hs : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have hhi : Tendsto (fun k : ℕ => (t (k+1):ℝ)/(fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) k) atTop (𝓝 1) := by
    have hmul : Tendsto (fun k : ℕ => ((t (k+1):ℝ)/(fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) (k+1)) *
        ((fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) (k+1)/(fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) k)) atTop (𝓝 1) := by
      simpa only [Function.comp_def,Pi.div_apply,one_mul] using (hlo.comp hs).mul hitModel_succ_ratio
    refine hmul.congr' ?_
    filter_upwards [eventually_hitModel_pos,hs.eventually eventually_hitModel_pos] with k hk hk'
    have hlog : Real.log (k:ℝ) ≠ 0 := by
      intro h
      simp [h] at hk
    have hlog' : Real.log (((k+1:ℕ):ℝ)) ≠ 0 := by
      intro h
      change (0:ℝ) < 2 * (((k+1:ℕ):ℝ)) * Real.log (((k+1:ℕ):ℝ)) at hk'
      rw [h,mul_zero] at hk'
      exact (lt_irrefl 0 hk')
    field_simp [hlog,hlog']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp hpi) (hhi.comp hpi) ?_ ?_
  · filter_upwards [hpos] with n hn
    apply div_le_div_of_nonneg_right _ hn.le
    change (t (piRestricted n):ℝ) ≤ (n:ℝ)
    exact_mod_cast (ht (piRestricted n) n).mpr le_rfl
  · filter_upwards [hpos] with n hn
    apply div_le_div_of_nonneg_right _ hn.le
    have hlt : n < t (piRestricted n+1) := by
      by_contra! hge
      have hc := (ht (piRestricted n+1) n).mp hge
      omega
    exact_mod_cast hlt.le

theorem count_scale_of_hit_scale (t : ℕ → ℕ)
    (ht : ∀ k n, t k ≤ n ↔ k ≤ piRestricted n)
    (h : (fun k => (t k:ℝ)) ~[atTop] (fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ))) :
    (fun n => (piRestricted n:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)/(2*Real.log (n:ℝ))) := by
  have hpi := count_tendsto t ht
  have hnorm := consecutive_hit_ratio t ht h
  have hlogn := log_tendsto.comp hpi
  have hl := log_at_one.comp hnorm
  have hdelta := (hl.add (tendsto_const_nhds (x:=Real.log 2))).div_atTop hlogn
  have hsmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogn
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)/Real.log (piRestricted n:ℝ))
      atTop (𝓝 1) := by
    have hlogsum : Tendsto (fun n : ℕ => 1 +
        (Real.log ((n:ℝ)/(fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) (piRestricted n))+Real.log 2) /
          Real.log (piRestricted n:ℝ) +
        Real.log (Real.log (piRestricted n:ℝ))/Real.log (piRestricted n:ℝ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def,id_eq,add_zero] using (tendsto_const_nhds.add hdelta).add hsmall
    refine hlogsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ),hpi.eventually (eventually_gt_atTop (1:ℕ)),
      hpi.eventually eventually_log_pos,hpi.eventually eventually_hitModel_pos]
      with n hn hp hL hM
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp' : 0 < (piRestricted n:ℝ) := by exact_mod_cast (show 0 < piRestricted n by omega)
    have h2p : (2:ℝ)*(piRestricted n:ℝ) ≠ 0 := (mul_pos (by norm_num) hp').ne'
    rw [Real.log_div hn'.ne' hM.ne',Real.log_mul h2p hL.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp'.ne']
    field_simp
    ring
  have hdiv : Tendsto (fun n : ℕ => (Real.log (n:ℝ)/Real.log (piRestricted n:ℝ)) /
      ((n:ℝ)/(fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) (piRestricted n))) atTop (𝓝 1) := by
    have hinv := hnorm.inv₀ (show (1:ℝ) ≠ 0 by norm_num)
    simpa only [div_eq_mul_inv,inv_one,one_mul] using hlog.mul hinv
  apply (isEquivalent_iff_tendsto_one eventually_model_ne).mpr
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),eventually_log_pos,
    hpi.eventually eventually_log_pos,hpi.eventually (eventually_gt_atTop (1:ℕ))]
    with n hn hnlog hplog hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp' : 0 < (piRestricted n:ℝ) := by exact_mod_cast (show 0 < piRestricted n by omega)
  change (Real.log (n:ℝ)/Real.log (piRestricted n:ℝ)) /
    ((n:ℝ)/(fun k : ℕ => 2*(k:ℝ)*Real.log (k:ℝ)) (piRestricted n)) = (piRestricted n:ℝ)/(fun n : ℕ => (n:ℝ)/(2*Real.log (n:ℝ))) n
  field_simp [hn'.ne',hnlog.ne',hplog.ne',hp'.ne']


/-- No kth prime prefix sum occurs too early. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ piRestricted n →
    (1-ε) * (2*(k:ℝ)*Real.log (k:ℝ)) ≤ (n:ℝ)

/-- At least k prime prefix sums occur by an index below the upper bound. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, k ≤ piRestricted n ∧
    (n:ℝ) ≤ (1+ε) * (2*(k:ℝ)*Real.log (k:ℝ))

theorem main : H1 → H2 → type_of% @MathOverflow434111.restricted_prime_number_theorem := by
  intro hl hu
  have he : ∀ k : ℕ, ∃ n : ℕ, k ≤ piRestricted n := by
    intro k
    obtain ⟨m,hm,hk⟩ := ((hu 1 zero_lt_one).and (eventually_ge_atTop k)).exists
    obtain ⟨n,hn,_⟩ := hm
    exact ⟨n,hk.trans hn⟩
  let t : ℕ → ℕ := fun k => Nat.find (he k)
  have ht (k n : ℕ) : t k ≤ n ↔ k ≤ piRestricted n :=
    ⟨fun hn => (Nat.find_spec (he k)).trans (count_mono hn),fun hn => Nat.find_min' (he k) hn⟩
  apply count_scale_of_hit_scale t ht
  apply (isEquivalent_iff_tendsto_one (eventually_hitModel_pos.mono fun _ hk => hk.ne')).mpr
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hε : 0 < (1-a)/2 := by linarith
    filter_upwards [hl ((1-a)/2) hε,eventually_hitModel_pos] with k hk hpos
    have hbound := hk (t k) ((ht k (t k)).mp le_rfl)
    change a < (t k:ℝ)/(2*(k:ℝ)*Real.log (k:ℝ))
    apply (lt_div_iff₀ hpos).2
    exact (mul_lt_mul_of_pos_right (show a < 1-(1-a)/2 by linarith) hpos).trans_le hbound
  · intro a ha
    have hε : 0 < (a-1)/2 := by linarith
    filter_upwards [hu ((a-1)/2) hε,eventually_hitModel_pos] with k hk hpos
    obtain ⟨n,hn,hbound⟩ := hk
    have hle : (t k:ℝ) ≤ (n:ℝ) := by exact_mod_cast (ht k n).mpr hn
    change (t k:ℝ)/(2*(k:ℝ)*Real.log (k:ℝ)) < a
    apply (div_lt_iff₀ hpos).2
    exact (hle.trans hbound).trans_lt (mul_lt_mul_of_pos_right (show 1+(a-1)/2 < a by linarith) hpos)

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2
