import FormalConjectures.ErdosProblems.«962»

/-!
# A fixed dyadic reciprocal-sum criterion for Erdős problem 962

For each dyadic shell, fix a power-of-two width before choosing a cell.
The two hypotheses concern harmonic density and the signed endpoint remainder
of the same explicitly prescribed smooth seeds. Each uses the square root
of the fixed width as its threshold. The quotient identity below counts
multiples in an aligned cell, and any counted cofactor is at most the width.

This is a sufficient criterion. The earlier reduction in PR #69900 separates
the eventual exponent estimate from the construction of its vanishing error.
The density versus remainder decomposition is the usual floor-sum identity.
The original problem is due to P. Erdős, "Extremal problems in number theory"
(1965) and "Problems and results on consecutive integers" (1976), as cited
in the Formal Conjectures statement.
-/
namespace OMA.R_Erdos962_erdos_962_R2
open Filter Real Finset
open scoped Classical Topology

/-- Uniform harmonic mass of smooth seeds in each prescribed interval. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∃ J : ℕ, ∀ j ≥ J,
    let H : ℕ := 2^⌊((j:ℝ)+1)^(1/2+ε)⌋₊
    ∀ a : ℕ, 2^j ≤ a*H → a*H ≤ 2^(j+1)+H →
      let S := (Finset.Icc (a+1) (2*(a+1))).filter
        (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
      Real.sqrt (H:ℝ) ≤ ∑ u ∈ S, (H:ℝ)/(u:ℝ)

/-- Uniform one-sided discrepancy in the two endpoint residues. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∃ J : ℕ, ∀ j ≥ J,
    let H : ℕ := 2^⌊((j:ℝ)+1)^(1/2+ε)⌋₊
    ∀ a : ℕ, 2^j ≤ a*H → a*H ≤ 2^(j+1)+H →
      let S := (Finset.Icc (a+1) (2*(a+1))).filter
        (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
      (∑ u ∈ S, (((((a*H+H)%u:ℕ):ℝ) - (((a*H)%u:ℕ):ℝ))/(u:ℝ))) < Real.sqrt (H:ℝ)

theorem main : H1 → H2 → type_of% @Erdos962.erdos_962 := by
  classical
  intro h₁ h₂
  let Smooth (H v : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ H

  let Cells (j H : ℕ) : Prop := ∀ a : ℕ, 2^j ≤ a*H → a*H ≤ 2^(j+1)+H →
    ∃ v : ℕ, a*H < v ∧ v ≤ (a+1)*H ∧ Smooth H v

  let Cover : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ j ≥ J,
    ∃ H : ℕ, 0 < H ∧ log (H:ℝ) ≤ C * log (↑(2^j : ℕ):ℝ)^(1/2+ε) ∧ Cells j H

  have hit_after {j H m : ℕ} (hH : 0 < H) (cell : Cells j H)
      (lo : 2^j ≤ m) (hi : m < 2^(j+1)) :
      ∃ v, m < v ∧ v ≤ m + 2*H ∧ Smooth H v := by
    let a := m/H + 1
    have prev := Nat.div_mul_le_self m H
    have next : m < a*H := by simpa [a,mul_comm] using Nat.lt_mul_div_succ m hH
    have endpt : a*H ≤ m+H := by dsimp [a]; rw [add_mul,one_mul]; omega
    obtain ⟨v,hlo,hhi,hs⟩ := cell a (lo.trans next.le) (by omega)
    exact ⟨v,next.trans hlo,by rw [add_mul,one_mul] at hhi; omega,hs⟩

  have block_lt_two_mul {j H m r : ℕ} (hH : 0 < H) (cell : Cells j H)
      (lo : 2^j ≤ m) (hi : m < 2^(j+1))
      (bad : ∀ i ∈ Set.Icc 1 r, ∃ p : ℕ, p.Prime ∧ r < p ∧ p ∣ m+i) : r < 2*H := by
    by_contra! h
    obtain ⟨v,lv,uv,sm⟩ := hit_after hH cell lo hi
    obtain ⟨p,hp,large,div⟩ := bad (v-m) ⟨by omega,by omega⟩
    have he : m+(v-m) = v := by omega
    have := sm p hp (he ▸ div)
    omega

  have log_nat_atTop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

  have fixed_exponent (cover : Cover) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, Erdos962.Erdos962Prop n r →
      log (r:ℝ) ≤ log (n:ℝ)^(1/2 + δ) := by
    let a : ℝ := 1/2+δ/2
    have ha : 0 < a := by dsimp [a]; linarith
    obtain ⟨C,hC,J,hJ⟩ := cover (δ/2) (by positivity)
    have hp := (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).comp log_nat_atTop
    filter_upwards [log_nat_atTop.eventually_ge_atTop 1,
      hp.eventually_ge_atTop (C+log 2+log (↑(2^J:ℕ):ℝ))] with n hn hg r hr
    let x := log (n:ℝ)
    change C+log 2+log (↑(2^J:ℕ):ℝ) ≤ x^(δ/2) at hg
    have hx : 1 ≤ x := hn
    have hxp : 1 ≤ x^a := Real.one_le_rpow hx ha.le
    have htwo : 0 ≤ log (2:ℝ) := Real.log_nonneg (by norm_num)
    have hbase : 0 ≤ log (↑(2^J:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
    have target : x^(1/2+δ) = x^a*x^(δ/2) := by
      rw [← Real.rpow_add (by positivity : 0 < x)]; congr 1; dsimp [a]; ring
    rw [show log (n:ℝ)^(1/2+δ) = x^(1/2+δ) from rfl,target]
    have absorb (v : ℝ) (hv : 0 ≤ v) (h : v ≤ x^(δ/2)) : v ≤ x^a*x^(δ/2) := calc
      v = 1*v := by ring
      _ ≤ _ := mul_le_mul hxp h hv (by positivity)
    rcases hr with ⟨m,hm,bad⟩
    by_cases hz : r = 0
    · simp only [hz,Nat.cast_zero,Real.log_zero]
      positivity
    have rp : 0 < r := Nat.pos_of_ne_zero hz
    obtain ⟨p,pp,rp',pd⟩ := bad 1 ⟨le_rfl,rp⟩
    have rm : r ≤ m := by have := Nat.le_of_dvd (by omega : 0 < m+1) pd; omega
    by_cases few : m < 2^J
    · have bound : log (r:ℝ) ≤ log (↑(2^J:ℕ):ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast rm.trans few.le)
      exact bound.trans (absorb _ hbase (by linarith))
    let j := Nat.log 2 m
    have hlow : 2^j ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hhigh : m < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) m
    obtain ⟨H,hH,width,cells⟩ := hJ j (Nat.le_log_of_pow_le (by decide) (by omega))
    have rH := block_lt_two_mul hH cells hlow hhigh bad
    have hm' : log (↑(2^j : ℕ):ℝ) ≤ x :=
      Real.log_le_log (by positivity) (by exact_mod_cast hlow.trans hm)
    have lo : 0 ≤ log (↑(2^j:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
    have w : log (H:ℝ) ≤ C*x^a := width.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lo hm' ha.le) hC)
    have rb : log (r:ℝ) ≤ log (2:ℝ) + log (H:ℝ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by exact_mod_cast rH.le)
    have hcoef : C + log 2 ≤ x^(δ/2) := by linarith
    have scale := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ x^a by positivity)
    nlinarith only [rb,w,scale,mul_le_mul_of_nonneg_right hxp htwo]

  have greatest_admissible (n : ℕ) : Erdos962.Erdos962Prop n (Erdos962.k n) := by
    classical
    apply Nat.findGreatest_spec (Nat.zero_le n)
    exact ⟨0,Nat.zero_le n,by intro i hi; have := hi.1; have := hi.2; omega⟩

  have exact_target (cover : Cover) : type_of% @Erdos962.erdos_962 := by
    let x (n : ℕ) := log (n:ℝ)
    let y (n : ℕ) := max 1 (log (Erdos962.k n:ℝ))
    let e (n : ℕ) := max 0 (log (y n)/log (x n) - 1/2)
    have py (n : ℕ) : 0 < y n := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have grow : ∀ᶠ n : ℕ in atTop, 1 < x n := log_nat_atTop.eventually_gt_atTop 1
    refine ⟨e,?_,?_⟩
    · intro δ hd
      filter_upwards [grow,fixed_exponent cover (show 0 < δ/2 by positivity)] with n hx hr
      have px : 0 < log (x n) := Real.log_pos hx
      have hy : y n ≤ x n^(1/2+δ/2) := max_le
        (Real.one_le_rpow hx.le (by linarith)) (hr _ (greatest_admissible n))
      have logy := Real.log_le_log (py n) hy
      rw [Real.log_rpow (zero_lt_one.trans hx)] at logy
      have quotient := (div_le_iff₀ px).mpr logy
      have he : 0 ≤ e n := le_max_left ..
      rw [abs_of_nonneg he]
      exact max_lt hd (by linarith only [quotient,hd])
    · filter_upwards [grow] with n hx
      have px : 0 < log (x n) := Real.log_pos hx
      have he : log (y n)/log (x n) ≤ 1/2+e n := by
        have h := le_max_right 0 (log (y n)/log (x n)-1/2)
        change _ ≤ 1/2+max 0 _; linarith only [h]
      have logy := (div_le_iff₀ px).mp he
      have back : y n ≤ x n^(1/2+e n) := by
        apply (Real.log_le_log_iff (py n) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)).mp
        rw [Real.log_rpow (zero_lt_one.trans hx)]
        exact logy
      exact (le_max_right 1 _).trans back
  let seeds (a H : ℕ) : Finset ℕ := by
    classical
    exact (Finset.Icc (a+1) (2*(a+1))).filter (Smooth H)

  let mass (H : ℕ) (S : Finset ℕ) : ℝ := ∑ u ∈ S, (H:ℝ)/(u:ℝ)

  let loss (A H : ℕ) (S : Finset ℕ) : ℝ :=
    ∑ u ∈ S, (((((A+H)%u:ℕ):ℝ) - ((A%u:ℕ):ℝ))/(u:ℝ))

  have count_identity (A H : ℕ) (S : Finset ℕ) (nz : ∀ u ∈ S, 0 < u) :
      (∑ u ∈ S, ((((A+H)/u:ℕ):ℝ) - ((A/u:ℕ):ℝ))) = mass H S - loss A H S := by
    unfold mass loss
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have up : (0:ℝ)<u := by exact_mod_cast nz u hu
    have lo : ((A%u:ℕ):ℝ)+(u:ℝ)*(A/u:ℕ) = A := by exact_mod_cast Nat.mod_add_div A u
    have hi : ((((A+H)%u:ℕ):ℝ))+(u:ℝ)*((A+H)/u:ℕ) = (A:ℝ)+H := by
      exact_mod_cast Nat.mod_add_div (A+H) u
    field_simp
    linarith only [lo,hi]

  have product_of_loss_lt_mass (a H : ℕ) (hl : loss (a*H) H (seeds a H) < mass H (seeds a H)) :
      ∃ u b : ℕ, u ∈ seeds a H ∧ 0 < b ∧ b ≤ H ∧ a*H < u*b ∧ u*b ≤ (a+1)*H := by
    classical
    have seed_lo : ∀ u ∈ seeds a H, a+1 ≤ u := by
      intro u hu
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have nz : ∀ u ∈ seeds a H, 0 < u := by intro u hu; have := seed_lo u hu; omega
    have eqn := count_identity (a*H) H (seeds a H) nz
    have exists_u : ∃ u ∈ seeds a H, a*H/u < (a*H+H)/u := by
      by_contra! none
      have hsum : (∑ u ∈ seeds a H, ((((a*H+H)/u:ℕ):ℝ)-((a*H/u:ℕ):ℝ))) ≤ 0 := by
        apply Finset.sum_nonpos
        intro u hu
        exact sub_nonpos.mpr (by exact_mod_cast none u hu)
      linarith only [hsum,eqn,hl]
    obtain ⟨u,hu,gap⟩ := exists_u
    let b := a*H/u+1
    have up := nz u hu
    have low : a*H < u*b := Nat.lt_mul_div_succ (a*H) up
    have high : u*b ≤ (a+1)*H := calc
      u*b ≤ u*((a*H+H)/u) := Nat.mul_le_mul_left _ gap
      _ = ((a*H+H)/u)*u := mul_comm _ _
      _ ≤ a*H+H := Nat.div_mul_le_self ..
      _ = (a+1)*H := by ring
    have bH : b ≤ H := by
      by_contra! h
      have bound := Nat.mul_le_mul (seed_lo u hu) (show H+1 ≤ b by omega)
      nlinarith only [bound,high]
    exact ⟨u,b,hu,Nat.zero_lt_succ _,bH,low,high⟩
  apply exact_target
  intro δ hδ
  let ε : ℝ := min δ (1/4)
  have he : 0 < ε := lt_min hδ (by norm_num)
  have hed : ε ≤ δ := min_le_left ..
  have heq : ε ≤ 1/4 := min_le_right ..
  obtain ⟨J₁, hJ₁⟩ := h₁ ε he heq
  obtain ⟨J₂, hJ₂⟩ := h₂ ε he heq
  let d : ℝ := 1/2+δ
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have base : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  let C := log (2:ℝ) * (2 / log (2:ℝ))^d
  refine ⟨C, by positivity, max (max J₁ J₂) 1, ?_⟩
  intro j hj
  have jpos : 1 ≤ j := (le_max_right ..).trans hj
  let H : ℕ := 2^⌊((j:ℝ)+1)^(1/2+ε)⌋₊
  have bound : log (H:ℝ) ≤ C * log (↑(2^j : ℕ):ℝ)^d := by
    have floorLe := Nat.floor_le (show 0 ≤ ((j:ℝ)+1)^(1/2+ε) by positivity)
    have powerLe : ((j:ℝ)+1)^(1/2+ε) ≤ ((j:ℝ)+1)^d :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [show 0 ≤ (j:ℝ) by positivity]) (by dsimp [d]; linarith)
    have logj : log (↑(2^j : ℕ):ℝ) = (j:ℝ)*log 2 := by simp [Real.log_pow]
    have limit : (j:ℝ)+1 ≤ (2/log 2) * log (↑(2^j:ℕ):ℝ) := by
      rw [logj]
      field_simp
      have h : 1 ≤ (j:ℝ) := by exact_mod_cast jpos
      linarith only [h]
    have posj : 0 ≤ log (↑(2^j:ℕ):ℝ) := by rw [logj]; positivity
    have extra := Real.rpow_le_rpow (show 0 ≤ (j:ℝ)+1 by positivity) limit hd
    rw [Real.mul_rpow (by positivity) posj] at extra
    have major := (floorLe.trans powerLe).trans extra
    rw [show log (H:ℝ) = (⌊((j:ℝ)+1)^(1/2+ε)⌋₊:ℝ)*log 2 by simp [H,Real.log_pow]]
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_right major base.le]
  refine ⟨H,by dsimp [H]; positivity,bound,?_⟩
  intro a lo hi
  have first := hJ₁ j (le_trans (le_trans (le_max_left ..) (le_max_left ..)) hj) a lo hi
  have second := hJ₂ j (le_trans (le_trans (le_max_right ..) (le_max_left ..)) hj) a lo hi
  change Real.sqrt (H:ℝ) ≤ mass H (seeds a H) at first
  change loss (a*H) H (seeds a H) < Real.sqrt (H:ℝ) at second
  obtain ⟨u,b,hu,hb,bH,lv,uv⟩ := product_of_loss_lt_mass a H (second.trans_le first)
  refine ⟨u*b,lv,uv,?_⟩
  intro p hp dvd
  rcases hp.dvd_mul.mp dvd with l | r
  · exact (Finset.mem_filter.mp hu).2 p hp l
  · exact (Nat.le_of_dvd hb r).trans bH

end OMA.R_Erdos962_erdos_962_R2
