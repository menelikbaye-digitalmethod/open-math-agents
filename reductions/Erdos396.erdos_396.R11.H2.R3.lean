import OMAReductions.R_Erdos396_erdos_396_R11

/-!
For the exact prime power `p^e` dividing a shifted term `n-i`, the initial `e`
quotients of `2*n` are even when `2*i<p`. All subsequent quotient parities are
those of the cofactor `m=(n-i)/p^e`. At the shortest possible cofactor length,
there must be a carry at every scale; the criterion is a single digit block.
-/
namespace OMA.R_Erdos396_erdos_396_R11_H2_R3
open Finset

/-- For a sustained chain of carries when doubling, the bottom digit creates
one and every subsequent digit must propagate it. -/
def H1 : Prop :=
  ∀ (p m e : ℕ) (_ : 2 ≤ p) (_ : 0 < e),
    (p ≤ 2*(m % p) ∧ ∀ d, 1 ≤ d → d < e → p ≤ 2*((m / p^d) % p)+1) ↔
      ∀ r, 1 ≤ r → r ≤ e → Odd ((2*m)/p^r)

/-- Search only on the deflated cofactors. The critical length has a local
per-digit test. In the surplus range an arbitrary selection of carries works. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k+1 < n ∧ ((k+1).factorial)^((k+1)^2) ∣ n+1 ∧
    (2*k+2).factorial ∣ n+1 ∧
    ∀ p : ℕ, p.Prime → 2*k+2 < p → ∀ i ≤ k, p ∣ n-i →
      let e := (n-i).factorization p
      let m := (n-i)/p^e
      let L := Nat.log p (2*m)
      e ≤ L ∧
      (e = L → p ≤ 2*(m % p) ∧ ∀ d, 1 ≤ d → d < e → p ≤ 2*((m/p^d)%p)+1) ∧
      (e < L → e ≤ ((Icc 1 L).filter (fun r => Odd ((2*m)/p^r))).card)

theorem deflate {p e m i n : ℕ} (hp : p.Prime) (he : 0<e)
    (hsmall : 2*i<p) (hdecomp : i+p^e*m=n) (r : ℕ) :
    (2*n)/p^(e+r)=(2*m)/p^r := by
  have hpe : p ≤ p^e := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos he
  have hlt : 2*i < p^e := lt_of_lt_of_le hsmall hpe
  have hx : 2*n = 2*i + p^e*(2*m) := by rw [← hdecomp]; ring
  rw [pow_add, ← Nat.div_div_eq_div_mul, hx, Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
    Nat.div_eq_of_lt hlt, zero_add]

private theorem odd_forces_power {b q : ℕ} (hq : Odd (b/q)) : q ≤ b := by
  by_contra! h
  rw [Nat.div_eq_of_lt h] at hq
  exact (by decide : ¬Odd (0 : ℕ)) hq

/-- Every carry scale at the original point comes from exactly one scale at
its deflated cofactor, including at the logarithmic cutoff on either side. -/
theorem exact_deflated_scales {p e m i n : ℕ} (hp : p.Prime) (he : 0<e)
    (hsmall : 2*i<p) (hdec : i+p^e*m=n) :
    ((Ico 1 (Nat.log p (2*n)+1)).filter (fun j => Odd ((2*n)/p^j))) =
      ((Icc 1 (Nat.log p (2*m))).filter (fun r => Odd ((2*m)/p^r))).image (fun r => e+r) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hb,ho⟩ := mem_filter.mp hj
    have hj1 := (mem_Ico.mp hb).1
    have hej : e<j := by
      by_contra! hje
      obtain ⟨a,ha⟩ := pow_dvd_pow p hje
      have hbase : p≤p^j := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hj1
      have hx : 2*n = 2*i + p^j*(2*(a*m)) := by rw [← hdec,ha]; ring
      rw [hx, Nat.add_mul_div_left _ _ (pow_pos hp.pos _),
        Nat.div_eq_of_lt (by omega : 2*i < p^j),zero_add] at ho
      obtain ⟨w,hw⟩ := ho
      omega
    let r := j-e
    have hsum : e+r=j := by dsimp [r]; omega
    have hf := deflate hp he hsmall hdec r
    rw [hsum] at hf
    rw [hf] at ho
    refine mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,ho⟩,hsum⟩
    · dsimp [r]; omega
    · exact Nat.le_log_of_pow_le hp.one_lt (odd_forces_power ho)
  · intro hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    obtain ⟨hb,ho⟩ := mem_filter.mp hr
    have hr1 := (mem_Icc.mp hb).1
    rw [← deflate hp he hsmall hdec r] at ho
    have hu := Nat.le_log_of_pow_le hp.one_lt (odd_forces_power ho)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,ho⟩

private theorem lift_carries {p e m i n : ℕ} (hp : p.Prime) (he : 0<e)
    (hsmall : 2*i<p) (hdecomp : i+p^e*m=n)
    (hw : e ≤ ((Icc 1 (Nat.log p (2*m))).filter (fun r => Odd ((2*m)/p^r))).card) :
    p ≤ Nat.sqrt (2*n) ∧ e ≤ ((Ico 1 (Nat.log p (2*n)+1)).filter
      (fun j => Odd ((2*n)/p^j))).card := by
  let W := (Icc 1 (Nat.log p (2*m))).filter (fun r => Odd ((2*m)/p^r))
  have translate (r : ℕ) (hr : r ∈ W) : 1 ≤ r ∧ Odd ((2*n)/p^(e+r)) := by
    obtain ⟨hb, hodd⟩ := mem_filter.mp hr
    exact ⟨(mem_Icc.mp hb).1, (deflate hp he hsmall hdecomp r) ▸ hodd⟩
  have hcard : 0 < W.card := lt_of_lt_of_le he hw
  obtain ⟨r, hr⟩ := card_pos.mp hcard
  obtain ⟨hr1, hodd⟩ := translate r hr
  refine ⟨Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ e+r)).trans
    (odd_forces_power hodd)), ?_⟩
  rw [exact_deflated_scales hp he hsmall hdecomp, card_image_of_injective _
    (fun _ _ h => Nat.add_left_cancel h)]
  exact hw

/-- The stronger factorial progression eliminates the finite intermediate
primes, so all remaining shifts are smaller than half the base. -/
private theorem above_cutoff {n k p i : ℕ} (hp : p.Prime) (hkn : k+1<n)
    (hkp : k+1<p) (hi : i ≤ k) (hF : (2*k+2).factorial ∣ n+1) (hd : p ∣ n-i) :
    2*k+2 < p := by
  by_contra! h
  have hdiv := Nat.dvd_sub (((hp.dvd_factorial).mpr h).trans hF) hd
  have hg : (n+1)-(n-i)=i+1 := by omega
  rw [hg] at hdiv
  have := Nat.le_of_dvd (Nat.succ_pos i) hdiv
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hA, hF, good⟩ := h2 k
  refine ⟨n, hkn, hA, ?_, ?_⟩
  all_goals
    intro p hp hpk hsize i hi hd
    have hcut := above_cutoff hp hkn hpk hi hF hd
    let e := (n-i).factorization p
    let m := (n-i)/p^e
    let L := Nat.log p (2*m)
    have he : 0<e := hp.factorization_pos_of_dvd (by omega) hd
    have hdiv : p^e ∣ n-i := (hp.pow_dvd_iff_le_factorization (by omega : n-i≠0)).mpr le_rfl
    have hdec : i+p^e*m=n := by dsimp [m]; rw [Nat.mul_div_cancel' hdiv]; omega
    obtain ⟨hbound, hcrit, hsur⟩ := good p hp hcut i hi hd
    have hw : e ≤ ((Icc 1 L).filter (fun r => Odd ((2*m)/p^r))).card := by
      by_cases hc : e=L
      · have chain := (h1 p m e hp.two_le he).mp (hcrit hc)
        have hall : ((Icc 1 L).filter (fun r => Odd ((2*m)/p^r))) = Icc 1 L := by
          apply filter_eq_self.mpr
          intro r hr
          obtain ⟨hl, hu⟩ := mem_Icc.mp hr
          exact chain r hl (hc ▸ hu)
        rw [hall,Nat.card_Icc]
        omega
      · exact hsur (lt_of_le_of_ne hbound hc)
    have hh := lift_carries hp he (by omega : 2*i<p) hdec hw
  · exact hh.2
  · omega
end OMA.R_Erdos396_erdos_396_R11_H2_R3
