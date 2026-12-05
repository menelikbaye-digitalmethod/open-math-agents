import OMAStatements.S_oeis_a336385
import Mathlib

-- Credit: @jsnider3

namespace OMAa336385

def cost (g p : ℕ) := if p ∣ g then p else p - 1

lemma totient_step {g p : ℕ} (hp : p.Prime) :
    (p*g).totient = cost g p * g.totient := by
  unfold cost
  split
  · exact Nat.totient_mul_of_prime_of_dvd hp ‹_›
  · exact Nat.totient_mul_of_prime_of_not_dvd hp ‹_›

def verify (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, g, t =>
    (t != 1 || P g) && (List.range (t+2)).all fun p =>
      if p ≥ 2 ∧ cost g p ∣ t ∧ p.Prime then
        verify P fuel (p*g) (t / cost g p)
      else true

lemma verify_sound {P : ℕ → Bool} (fuel : ℕ) {g t x : ℕ}
    (hg : 0 < g) (hx : 0 < x) (hd : g ∣ x)
    (he : x.totient = t * g.totient) (hv : verify P fuel g t = true) : P x = true := by
  induction fuel generalizing g t with
  | zero => simp [verify] at hv
  | succ fuel ih =>
    obtain ⟨hbase, hstep⟩ := Bool.and_eq_true_iff.mp hv
    by_cases h : x = g
    · subst x
      have ht := Nat.totient_pos.mpr hg
      have : t = 1 := by nlinarith
      simpa [this] using hbase
    obtain ⟨z, hz⟩ := hd
    have hz1 : z ≠ 1 := by rintro rfl; simp_all
    obtain ⟨p, hp, hpz⟩ := Nat.exists_prime_and_dvd hz1
    have hpg : p*g ∣ x := by rw [hz, Nat.mul_comm p]; exact Nat.mul_dvd_mul_left g hpz
    obtain ⟨u, hu⟩ := Nat.totient_dvd_of_dvd hpg
    rw [totient_step hp, mul_right_comm (cost g p), mul_comm (cost g p) u] at hu
    have ht : t = u * cost g p := Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hg) (he.symm.trans hu)
    have hc : 0 < cost g p := by unfold cost; split <;> have := hp.two_le <;> omega
    have hct : cost g p ∣ t := by rw [ht]; exact dvd_mul_left _ _
    have htpos : 0 < t := by have := Nat.totient_pos.mpr hx; rw [he] at this; exact Nat.pos_of_mul_pos_right this
    have hbound := Nat.le_of_dvd htpos hct
    have hplt : p < t+2 := by unfold cost at hbound; split at hbound <;> omega
    have hv' := List.all_eq_true.mp hstep p (List.mem_range.mpr hplt)
    simp [hp.two_le, hct, hp] at hv'
    apply ih (Nat.mul_pos hp.pos hg) hpg _ hv'
    rw [ht, Nat.mul_div_cancel _ hc, totient_step hp, he, ht]
    ac_rfl

def checkPair (M N : ℕ) : Bool :=
  (List.range (M.gcd N + 1)).all fun g =>
    if 0 < g ∧ g ∣ M ∧ g ∣ N then
      verify (fun x => verify (fun y =>
        decide (x.gcd y ≠ g ∨ x*y = 925444 ∨ x*y = 2776332)) 16 g (N/g)) 16 g (M/g)
    else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma certificate :
    (List.range 482).all (fun a =>
      if 0 < a ∧ a ∣ 231361 then checkPair (481+a) (481+231361/a) else true) = true := by
  decide

lemma classified {x y g t u : ℕ} (hg : g = x.gcd y)
    (hx : 0 < x) (hy : 0 < y)
    (ht : x.totient = t*g.totient) (hu : y.totient = u*g.totient)
    (hs : g*t ≤ g*u) (he : (g*t)*(g*u) = 481*(g*t+g*u)) :
    x*y = 925444 ∨ x*y = 2776332 := by
  have hgpos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left y hx
  have htpos : 0 < t := by
    have h := Nat.totient_pos.mpr hx
    rw [ht] at h
    exact Nat.pos_of_mul_pos_right h
  let M := g*t
  let N := g*u
  change M ≤ N at hs
  change M*N = 481*(M+N) at he
  have hm : 0 < M := Nat.mul_pos hgpos htpos
  have hm' : 481 < M := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right N h]
  let a := M-481
  let b := N-481
  have ha : M = 481+a := by dsimp [a]; omega
  have hb : N = 481+b := by dsimp [b]; omega
  have hab : a*b = 231361 := by rw [ha,hb] at he; nlinarith
  have hal : a < 482 := by
    by_contra! h
    have h' : 482 ≤ b := le_trans h (Nat.sub_le_sub_right hs 481)
    nlinarith [Nat.mul_le_mul h h']
  have hap : 0 < a := by dsimp [a]; omega
  have had : a ∣ 231361 := ⟨b, hab.symm⟩
  have hdiv : 231361/a = b := by rw [← hab, Nat.mul_div_cancel_left _ hap]
  have hv := List.all_eq_true.mp certificate a (List.mem_range.mpr hal)
  simp only [hap, had, and_self, if_true, hdiv, ← ha, ← hb] at hv
  have hdM : g ∣ M := dvd_mul_right _ _
  have hdN : g ∣ N := dvd_mul_right _ _
  have hgg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left N hm) (Nat.dvd_gcd hdM hdN)
  have hc := List.all_eq_true.mp hv g (List.mem_range.mpr (Nat.lt_succ_of_le hgg))
  simp only [hgpos, hdM, hdN, and_self, if_true, M, N, Nat.mul_div_cancel_left _ hgpos] at hc
  have hx' := verify_sound 16 hgpos hx (hg ▸ Nat.gcd_dvd_left x y) ht hc
  have hy' := verify_sound 16 hgpos hy (hg ▸ Nat.gcd_dvd_right x y) hu hx'
  simpa [hg] using hy'

lemma product_cases {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : (x*y).totient = 481*(x.totient+y.totient)) :
    x*y = 925444 ∨ x*y = 2776332 := by
  let g := x.gcd y
  obtain ⟨t, ht⟩ := Nat.totient_dvd_of_dvd (Nat.gcd_dvd_left x y)
  obtain ⟨u, hu⟩ := Nat.totient_dvd_of_dvd (Nat.gcd_dvd_right x y)
  change x.totient = g.totient * t at ht
  change y.totient = g.totient * u at hu
  have h := Nat.totient_gcd_mul_totient_mul x y
  change g.totient * (x*y).totient = x.totient * y.totient * g at h
  rw [he, ht, hu] at h
  have hgpos : 0 < g.totient := Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left y hx)
  have h' : g.totient^2 * (481*(t+u)) = g.totient^2 * (t*u*g) := by linear_combination h
  have hc := Nat.eq_of_mul_eq_mul_left (pow_pos hgpos 2) h'
  have he' : (g*t)*(g*u) = 481*(g*t+g*u) := by linear_combination g * hc.symm
  rw [mul_comm] at ht hu
  rcases le_total (g*t) (g*u) with hs | hs
  · exact classified rfl hx hy ht hu hs he'
  · have hrev : (g*u)*(g*t) = 481*(g*u+g*t) := by simpa [mul_comm, add_comm] using he'
    have hswap : g = y.gcd x := Nat.gcd_comm x y
    simpa [Nat.mul_comm y x] using classified hswap hy hx hu ht hs hrev

end OMAa336385

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336385.main) := by
  intro h
  have hl := h 481 (by decide) (by norm_num)
  have hs : OMA.S_oeis_a336385.S 481 ⊆ ({925444, 2776332} : Set ℕ) := by
    rintro k ⟨x, y, hx, hy, rfl, he⟩
    exact OMAa336385.product_cases hx hy he
  have hc := Set.ncard_le_ncard hs (by simp)
  have hp : ({925444, 2776332} : Set ℕ).ncard = 2 := by simp
  rw [hp] at hc
  exact (Nat.not_lt_of_ge hc) hl
