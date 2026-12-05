import OMAStatements.S_mo_360317

namespace OMA.S_mo_360317
open Finset Filter Real

private theorem dpos (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) : 0 < density s := by
  apply Finset.prod_pos
  intro p h
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  exact div_pos (by linarith) (by linarith)

private theorem evalQ (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) (h₂ : 2 ∈ s) :
    quarter s = modulus s * density s * 2 ^ s.card / 4 := by
  classical
  let f := fun t : Finset ℕ => (∏ p ∈ t, weightA p) * ∏ p ∈ s \ t, weightB p
  have hf : f ∅ = 0 := by
    simp only [f, prod_empty, one_mul, sdiff_empty]
    exact prod_eq_zero h₂ (by norm_num [weightB])
  have h₀ : ∅ ∈ s.powerset := by simp
  have hs : ∑ t ∈ s.powerset.erase ∅, f t = ∏ p ∈ s, (weightA p + weightB p) := by
    rw [Finset.prod_add, ← Finset.sum_erase_add _ f h₀, hf, add_zero]
  have hprod : density s * ∏ p ∈ s, (weightA p + weightB p) = 2 ^ s.card := by
    unfold density
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p h
    have h₂' : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    have h₁' : (p:ℝ) - 1 ≠ 0 := by linarith
    have h₀' : (p:ℝ) ≠ 0 := by linarith
    unfold weightA weightB
    field_simp
    <;> ring
  unfold quarter
  change modulus s * density s ^ 2 / 4 * (∑ t ∈ s.powerset.erase ∅, f t) = _
  rw [hs]
  calc
    _ = modulus s * density s * (density s * ∏ p ∈ s, (weightA p + weightB p)) / 4 := by ring
    _ = _ := by rw [hprod]

private theorem eventually_large (c : ℝ) (hc : 0 < c) :
    ∀ᶠ h : ℝ in atTop, 4 * h < (2:ℝ) ^ (primesFor h c).card ∧ 2 ∈ primesFor h c := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let K := 1 + 1/c
  have hK : 0 < K := by dsimp [K]; positivity
  have hpow := tendsto_rpow_atTop hc
  have hroot := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp hpow
  filter_upwards [eventually_ge_atTop (1:ℝ), hpow.eventually (eventually_ge_atTop (8:ℝ)),
    hroot.eventually (eventually_gt_atTop (64*K/L^2))] with h hh hx hroot'
  let x := h ^ c
  let n := ⌊x⌋₊
  let s := primesFor h c
  change 8 ≤ x at hx
  change 64*K/L^2 < x ^ (1/2:ℝ) at hroot'
  have hx0 : 0 < x := by linarith
  have hn : 4 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnhi : (n:ℝ) ≤ x := Nat.floor_le hx0.le
  have hnlo : x / 2 ≤ n := by linarith [Nat.lt_floor_add_one x]
  have hs : s.card = Nat.primeCounting n := Nat.primesLE_card_eq_primeCounting _
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hlgn : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) hnhi
  have hpi := Chebyshev.pi_ge n
  rw [div_le_iff₀ hlogn, ← hs] at hpi
  have hlogn1 : Real.log ((n:ℝ) + 1) ≤ (n:ℝ) * L / 2 := by
    have aux : ∀ j : ℕ, 2*(j+3)+2 ≤ 2^(j+3) := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        rw [show j+1+3 = (j+3)+1 by omega, pow_succ]
        omega
    have hn8 : 8 ≤ n := Nat.le_floor (by norm_num; linarith)
    have htN : n + 1 ≤ 2 ^ (n/2) := by
      have h := aux (n/2-3)
      rw [show n/2-3+3 = n/2 by omega] at h
      omega
    have ht : ((n:ℝ) + 1) ≤ (2:ℝ) ^ (n/2) := by exact_mod_cast htN
    have hu : Real.log ((n:ℝ) + 1) ≤ ((n/2 : ℕ):ℝ)*L := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) ht
    have hv : 2 * ((n/2 : ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have hh := mul_le_mul_of_nonneg_right hv hL.le
    linarith only [hu, hh]
  have hcoef : (n:ℝ) * L / 2 ≤ (s.card:ℝ) * Real.log n := by
    change (n:ℝ) * L - Real.log ((n:ℝ)+1) ≤ _ at hpi
    linarith only [hpi, hlogn1]
  have hi : x / 4 * L ≤ (s.card : ℝ) * Real.log x := by
    have hh := mul_le_mul_of_nonneg_right hnlo hL.le
    have hh' := hcoef.trans (mul_le_mul_of_nonneg_left hlgn (show 0 ≤ (s.card:ℝ) by positivity))
    linarith only [hh, hh']
  have hlo : Real.log x ≤ 4 * x ^ (1/4:ℝ) := by
    linarith only [Real.log_le_rpow_div hx0.le (show (0:ℝ) < 1/4 by norm_num)]
  have hsquare : (x ^ (1/4:ℝ))^2 = x ^ (1/2:ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hlsq : (Real.log x)^2 ≤ 16 * x ^ (1/2:ℝ) := by
    calc
      _ ≤ (4 * x ^ (1/4:ℝ))^2 := pow_le_pow_left₀ hlogx.le hlo _
      _ = _ := by rw [mul_pow, hsquare]; norm_num
  have hm : x ^ (1/2:ℝ) * x ^ (1/2:ℝ) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  have ht : 16*K*x ^ (1/2:ℝ) < x/4*L^2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hL)] at hroot'
    have hp := mul_lt_mul_of_pos_right hroot' (Real.rpow_pos_of_pos hx0 (1/2:ℝ))
    calc
      _ = (64 * K * x ^ (1/2:ℝ))/4 := by ring
      _ < (x ^ (1/2:ℝ) * L^2 * x ^ (1/2:ℝ))/4 := by linarith only [hp]
      _ = _ := by calc
        _ = (x ^ (1/2:ℝ) * x ^ (1/2:ℝ)) * L^2 / 4 := by ring
        _ = _ := by rw [hm]; ring
  have hlogc : Real.log x = c * Real.log h := by
    exact Real.log_rpow (by linarith) _
  have hlog4 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hlogh : Real.log h = Real.log x / c := (eq_div_iff hc.ne').2 (by rw [hlogc]; ring)
  have hlog4h : Real.log (4 * h) ≤ K * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith), hlogh]
    dsimp [K]
    linarith only [hlog4, show Real.log x / c = 1/c * Real.log x by ring]
  have key : Real.log (4*h) * Real.log x < ((s.card:ℝ) * L) * Real.log x := by
    calc
      _ ≤ (K * Real.log x) * Real.log x := mul_le_mul_of_nonneg_right hlog4h hlogx.le
      _ = K * (Real.log x)^2 := by ring
      _ ≤ K * (16*x ^ (1/2:ℝ)) := mul_le_mul_of_nonneg_left hlsq hK.le
      _ = 16*K*x ^ (1/2:ℝ) := by ring
      _ < x/4*L^2 := ht
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hi hL.le
        calc
          _ = x / 4 * L * L := by ring
          _ ≤ (s.card:ℝ) * Real.log x * L := h
          _ = _ := by ring
  refine ⟨?_, ?_⟩
  · apply (Real.log_lt_log_iff (by linarith) (by positivity)).mp
    rw [Real.log_pow]
    exact lt_of_mul_lt_mul_right key hlogx.le
  · change 2 ∈ Nat.primesLE n
    exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩

end OMA.S_mo_360317

open OMA.S_mo_360317 Finset Filter in
theorem OMA.solution : type_of% @OMA.S_mo_360317.main := by
  refine ⟨evalQ, ?_, ?_⟩
  ·
    intro c hc _
    filter_upwards [eventually_large c hc] with h hh
    let s := primesFor h c
    have hp : ∀ p ∈ s, Nat.Prime p := fun p h => (Nat.mem_primesLE.mp h).2
    have hd := dpos s hp
    have hq : 0 < modulus s := by
      apply Finset.prod_pos
      intro p h
      exact_mod_cast (hp p h).pos
    change modulus s * h * density s < quarter s
    rw [evalQ s hp hh.2]
    have hh' : h < (2:ℝ) ^ s.card / 4 := by linarith only [hh.1]
    calc
      _ = (modulus s * density s) * h := by ring
      _ < (modulus s * density s) * ((2:ℝ) ^ s.card / 4) := mul_lt_mul_of_pos_left hh' (mul_pos hq hd)
      _ = _ := by ring
  · intro c hc h hh
    have hx : h ^ c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh hc
    have hs : primesFor h c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp', hprime⟩ := Nat.mem_primesLE.mp hp
      have hf : ⌊h ^ c⌋₊ ≤ 1 := Nat.floor_mono hx |>.trans (by norm_num)
      have := hprime.two_le
      omega
    rw [hs]
    simp [quarter, modulus, density]
    linarith
