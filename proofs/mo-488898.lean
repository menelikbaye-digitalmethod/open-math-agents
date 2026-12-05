import OMAStatements.S_mo_488898
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open OMA.S_mo_488898

private def eps (n : ℤ) : ℤ := if Even n then 1 else -1

private lemma eps_add (m n : ℤ) : eps (m+n) = eps m * eps n := by
  unfold eps
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp [Int.even_add, hm, hn]

private noncomputable def alt (a : ℤ → ℤ) : ℤ := ∑ᶠ n, eps n * a n

private lemma alt_add {a b : ℤ → ℤ} (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) : alt (a+b) = alt a + alt b := by
  unfold alt
  simp only [Pi.add_apply, mul_add]
  exact finsum_add_distrib (Function.HasFiniteSupport.mul_right eps ha)
    (Function.HasFiniteSupport.mul_right eps hb)

private lemma alt_shift (a : ℤ → ℤ) (k : ℤ) :
    alt (fun n => a (n+k)) = eps k * alt a := by
  unfold alt
  rw [mul_finsum]
  calc
    _ = ∑ᶠ n, eps k * (eps ((Equiv.addRight k) n) * a ((Equiv.addRight k) n)) := by
      apply congrArg finsum
      funext n
      change eps n * a (n+k) = eps k * (eps (n+k) * a (n+k))
      rw [eps_add]
      unfold eps
      split_ifs <;> ring
    _ = _ := finsum_comp_equiv (Equiv.addRight k) (f := fun n => eps k * (eps n * a n))

theorem OMA.solution : type_of% @OMA.S_mo_488898.main := by
  classical
  intro C _ _ _ _ _ _ _ K _ D L hL hF i
  let d (X : C) (n : ℤ) : ℤ := Module.finrank K (D.H X n)
  let e (X : C) := alt (d X)
  have bd (X : C) : (Function.support (d X)).Finite := by
    apply (D.bounded X).subset
    intro n hn
    simpa [Function.mem_support, d] using hn
  have tri (T : Triangle C) (hT : T ∈ distTriang C) : e T.obj₂ = e T.obj₁ + e T.obj₃ := by
    obtain ⟨f, g, h, hfg, hgh, hhf⟩ := D.triangle T hT
    letI (X : C) (n : ℤ) := D.finite X n
    let a (n : ℤ) : ℤ := Module.finrank K (f n).range
    let b (n : ℤ) : ℤ := Module.finrank K (g n).range
    let c (n : ℤ) : ℤ := Module.finrank K (h n).range
    have rd {V W : ModuleCat K} [FiniteDimensional K V] (m : V →ₗ[K] W) :
        (Module.finrank K m.range : ℤ) + Module.finrank K m.ker = Module.finrank K V := by
      exact_mod_cast m.finrank_range_add_finrank_ker
    have fs {X : C} (Y : ℤ → ModuleCat K) (m : ∀ n, D.H X n →ₗ[K] Y n) :
        (Function.support (fun n => (Module.finrank K (m n).range : ℤ))).Finite := by
      apply (bd X).subset
      intro n hn hn'
      change (Module.finrank K (m n).range : ℤ) ≠ 0 at hn
      change (Module.finrank K (D.H X n) : ℤ) = 0 at hn'
      have hr := rd (m n)
      omega
    have ha : (Function.support a).Finite := fs _ f
    have hb : (Function.support b).Finite := fs _ g
    have hc : (Function.support c).Finite := fs _ h
    have hc' : (Function.support (fun n => c (n + (-1)))).Finite :=
      hc.preimage_embedding (Equiv.addRight (-1)).toEmbedding
    have A' (n : ℤ) : d T.obj₁ (n+1) = a (n+1) + c n := by
      have he : (f (n+1)).ker = (h n).range := LinearMap.exact_iff.mp (hhf n)
      have hr := rd (f (n+1))
      rw [he] at hr
      exact hr.symm
    have A : d T.obj₁ = a + (fun n => c (n + (-1))) := by
      funext n
      change _ = a n + c (n + (-1))
      simpa only [show n + (-1) + 1 = n by omega] using A' (n + (-1))
    have B : d T.obj₂ = b + a := by
      funext n
      have he : (g n).ker = (f n).range := LinearMap.exact_iff.mp (hfg n)
      have hr := rd (g n)
      rw [he] at hr
      exact hr.symm
    have E : d T.obj₃ = c + b := by
      funext n
      have he : (h n).ker = (g n).range := LinearMap.exact_iff.mp (hgh n)
      have hr := rd (h n)
      rw [he] at hr
      exact hr.symm
    dsimp [e]
    rw [A, B, E, alt_add hb ha, alt_add ha hc', alt_add hc hb, alt_shift]
    have : eps (-1) = -1 := by norm_num [eps, Int.even_iff]
    rw [this]
    ring
  have point (X : C) (r : ℤ) (hr : ∀ n, d X n = if n = 0 then r else 0) : e X = r := by
    unfold e alt
    rw [finsum_eq_single _ 0]
    · simp [hr, eps]
    · intro n hn
      simp [hr, hn]
  have eF : e (⨁ L) = 4 := point _ 4 (by intro n; by_cases hn : n = 0 <;> simp [d, hF, hn])
  have eL : e (L i) = 1 := point _ 1 (by intro n; by_cases hn : n = 0 <;> simp [d, hL, hn])
  have obstruction {X : C} (h : FromCones (⨁ L) X) : (4 : ℤ) ∣ e X := by
    induction h with
    | generator => simp [eF]
    | @ofIso X Y h iso ih =>
        have eq : d X = d Y := funext (fun n => congrArg (fun m : ℕ => (m : ℤ)) (D.iso_dim iso n))
        simpa only [e, eq] using ih
    | @shift X k h ih =>
        have eq : d ((shiftFunctor C k).obj X) = fun n => d X (n+k) :=
          funext (fun n => congrArg (fun m : ℕ => (m : ℤ)) (D.shift_dim X k n))
        dsimp [e] at ih ⊢
        rw [eq, alt_shift]
        exact dvd_mul_of_dvd_right ih _
    | cone T hT h1 h2 ih1 ih2 =>
        have he : e T.obj₃ = e T.obj₂ - e T.obj₁ := by linarith [tri T hT]
        rw [he]
        exact dvd_sub ih2 ih1
  constructor
  · intro h
    have hh := obstruction h
    rw [eL] at hh
    norm_num at hh
  · exact ⟨biproduct.ι L i, biproduct.π L i, biproduct.ι_π_self L i⟩
