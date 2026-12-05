import OMAStatements.S_mo_182455

noncomputable section

namespace OMA.Growth

open Set Filter MeasureTheory OMA.S_mo_182455
open scoped Topology

def q (j : ℕ) := 4^j

theorem qpos (j : ℕ) : 0 < q j := by unfold q; positivity

theorem qmono : StrictMono q := pow_right_strictMono₀ (by decide)

def block (j : ℕ) (bits : Fin (q j) → Bool) : BinaryWord :=
  ⟨2*q j+1,fun i => if i.val < q j then true else
    if h : q j < i.val then bits ⟨i.val - q j - 1, by have := i.isLt; omega⟩ else false⟩

def code : Set BinaryWord := {w | ∃ j bits, w = block j bits}

def family (a : BinaryStream) : Set BinaryWord := if a 0 = false then code else ∅

def z : BinaryStream := fun _ => false

theorem begin_true (j : ℕ) (bits : Fin (q j) → Bool) (a : BinaryStream) :
    prepend (block j bits) a 0 = true := by simp [prepend,block,qpos]

theorem collision {j k : ℕ} {u : Fin (q j) → Bool} {v : Fin (q k) → Bool}
    {b : BinaryStream} (hu : InCylinder (block j u) b) (hv : InCylinder (block k v) b) : j = k := by
  have no {i l : ℕ} {x : Fin (q i) → Bool} {y : Fin (q l) → Bool}
      (hi : InCylinder (block i x) b) (hl : InCylinder (block l y) b) (h : i < l) : False := by
    have hh := qmono h
    have h₁ := hi ⟨q i,by change q i < 2*q i+1; omega⟩
    have h₂ := hl ⟨q i,by change q i < 2*q l+1; omega⟩
    simp [block,hh] at h₁ h₂
    exact Bool.noConfusion (h₁.symm.trans h₂)
  exact le_antisymm (le_of_not_gt (no hv hu)) (le_of_not_gt (no hu hv))

theorem block_inj (j : ℕ) : Function.Injective (block j) := by
  intro x y h
  have hfun := (Sigma.mk.inj_iff.mp h).2
  have he : (block j x).2 = (block j y).2 := eq_of_heq hfun
  funext t
  let i : Fin (2*q j+1) := ⟨q j+t.val+1,by have := t.isLt; omega⟩
  have ht : ¬ i.val < q j := by dsimp [i]; omega
  have ht' : q j < i.val := by dsimp [i]; omega
  have hi := congrFun he i
  simpa [block,ht,ht',i,show q j+t.val+1-q j-1=t.val by omega] using hi

theorem admissible : Admissible family := by
  refine ⟨?_,?_,?_⟩
  · intro a w hw
    unfold family at hw
    split at hw
    · obtain ⟨j,b,rfl⟩ := hw
      exact Nat.zero_lt_succ _
    · exact False.elim hw
  · intro a u v hu hv ⟨b,hub,hvb⟩
    unfold family at hu hv
    split at hu
    · rename_i ha
      rw [if_pos ha] at hv
      obtain ⟨j,x,rfl⟩ := hu
      obtain ⟨k,y,rfl⟩ := hv
      have h := collision hub hvb
      subst k
      congr 1
      funext i
      let t : Fin (2*q j+1) := ⟨q j+i.val+1,by have := i.isLt; omega⟩
      have ht : ¬ t.val < q j := by dsimp [t]; omega
      have ht' : q j < t.val := by dsimp [t]; omega
      have e := (hub t).symm.trans (hvb t)
      simpa [block,ht,ht',t,show q j+i.val+1-q j-1=i.val by omega] using e
    · exact False.elim hu
  · exact fun n => ⟨1,fun a b hab w hw => by simp [family,hab 0 (by decide)]⟩

theorem path_iff (ws : List BinaryWord) :
    TreePath family z ws ↔ ws = [] ∨ ∃ j bits, ws = [block j bits] := by
  constructor
  · intro hw
    cases hw with
    | root => exact Or.inl rfl
    | @step _ w tail hm ht =>
      change w ∈ code at hm
      obtain ⟨j,b,rfl⟩ := hm
      cases ht with
      | root => exact Or.inr ⟨j,b,rfl⟩
      | step he _ => simpa [family,begin_true] using he
  · rintro (rfl|⟨j,b,rfl⟩)
    · exact .root z
    · exact .step (show block j b ∈ code from ⟨j,b,rfl⟩) (.root _)

theorem finite_ball (n : ℕ) : (ball family z n).Finite := by
  let f (s : Σ i : Fin n, Fin i.val → Bool) : List BinaryWord := [⟨s.1.val,s.2⟩]
  apply ((Set.finite_range f).insert []).subset
  intro ws ⟨hw,hn⟩
  rcases (path_iff ws).mp hw with rfl|⟨j,b,rfl⟩
  · exact Or.inl rfl
  · right
    have h : 2*q j+1 < n := by simpa [block] using hn
    exact ⟨⟨⟨_,h⟩,(block j b).2⟩,rfl⟩

def level (j : ℕ) := 2*q j+2

theorem mem_ball {j : ℕ} (bits : Fin (q j) → Bool) :
    [block j bits] ∈ ball family z (level j) :=
  ⟨(path_iff _).mpr (.inr ⟨j,bits,rfl⟩),by simp [block,level]⟩

theorem lower (j : ℕ) : 2 ^ q j ≤ (ball family z (level j)).ncard := by
  let f (bits : Fin (q j) → Bool) := [block j bits]
  have hf : Function.Injective f := fun _ _ h => block_inj j (by simpa [f] using h)
  have hsub : Set.range f ⊆ ball family z (level j) := by rintro _ ⟨b,rfl⟩; exact mem_ball b
  have h := Set.ncard_le_ncard hsub (finite_ball _)
  simpa [Set.ncard_range_of_injective hf] using h

theorem plateau (j : ℕ) : ball family z (2*level j) = ball family z (level j) := by
  ext ws
  constructor
  · rintro ⟨hw,hn⟩
    refine ⟨hw,?_⟩
    rcases (path_iff ws).mp hw with rfl|⟨k,b,rfl⟩
    · simp [level]
    · have h : 2*q k+1 < 2*(2*q j+2) := by simpa [block,level] using hn
      have hjk : k ≤ j := by
        by_contra! hlt
        have hq := qmono.monotone (Nat.succ_le_iff.mpr hlt)
        have hstep : q (j+1) = 4*q j := by simp [q,pow_succ,mul_comm]
        rw [hstep] at hq
        have := qpos j
        omega
      have := qmono.monotone hjk
      simp [block,level]
      omega
  · rintro ⟨hw,hn⟩
    exact ⟨hw,by omega⟩

theorem level_top : Tendsto level atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => j) _ tendsto_id
  intro j
  have h : j ≤ q j := qmono.id_le j
  unfold level
  omega

theorem no_limit (s : ℝ) (h : Tendsto (rate family z) atTop (𝓝 s)) : False := by
  have h₁ := h.comp level_top
  have h₂ := h.comp (show Tendsto (fun j => 2*level j) atTop atTop from
    tendsto_atTop_mono (fun j => by have := Nat.zero_le (level j); omega) level_top)
  have hscale : (fun j => rate family z (2*level j)) =
      fun j => rate family z (level j) / 2 := by
    funext j
    simp [rate,plateau,Nat.cast_mul]
    ring
  change Tendsto (fun j => rate family z (2*level j)) atTop (𝓝 s) at h₂
  rw [hscale] at h₂
  have he := tendsto_nhds_unique h₂ (h₁.div_const 2)
  have hs : s = 0 := by linarith
  have hlo (j : ℕ) : Real.log 2 / 4 ≤ rate family z (level j) := by
    have hc : (2:ℝ) ^ q j ≤ ((ball family z (level j)).ncard:ℝ) := by exact_mod_cast lower j
    have hg := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at hg
    have hq : (1:ℝ) ≤ q j := by exact_mod_cast qpos j
    have hl := Real.log_pos (by norm_num : 1 < (2:ℝ))
    unfold rate
    apply (le_div_iff₀ (by unfold level; positivity : (0:ℝ) < (level j:ℕ))).mpr
    apply le_trans _ hg
    simp only [level,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hl.le]
  have := le_of_tendsto_of_tendsto' tendsto_const_nhds h₁ hlo
  rw [hs] at this
  linarith [Real.log_pos (by norm_num : 1 < (2:ℝ))]

end OMA.Growth

end

open Set Filter MeasureTheory OMA.S_mo_182455 OMA.Growth in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182455.main) := by
  intro h
  have hm : Measurable leftShift := measurable_pi_lambda _ (fun i => measurable_pi_apply (i+1))
  have hi : MeasurePreserving leftShift (Measure.dirac z) (Measure.dirac z) :=
    ⟨hm,by rw [Measure.map_dirac' hm]; rfl⟩
  have ha := h family admissible (Measure.dirac z) inferInstance hi
  rw [ae_dirac_eq] at ha
  obtain ⟨s,hs⟩ := ha
  exact no_limit s hs
