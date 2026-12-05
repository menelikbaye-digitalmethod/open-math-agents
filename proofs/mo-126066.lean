import OMAStatements.S_mo_126066
import Mathlib

-- The rectangular witness 68+55i is from the first merged proof.
-- This proof tests ordinary integer norms throughout its interior.
open OMA.S_mo_126066

private theorem prime_of_prime_norm {z : GaussianInt} (hp : z.norm.natAbs.Prime) : Prime z := by
  apply irreducible_iff_prime.mp
  refine ⟨fun hu => hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu), ?_⟩
  intro a b h
  rw [h, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at hp
  rcases hp with ⟨_,hb⟩ | ⟨_,ha⟩
  exacts [Or.inr (Zsqrtd.norm_eq_one_iff.mp hb), Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)]

/-- A Gaussian prime divides a rational prime, so its norm is that prime or its square. -/
private theorem norm_of_prime {z : GaussianInt} (hz : Prime z) :
    ∃ p : ℕ, p.Prime ∧ (z.norm.natAbs = p ∨ z.norm.natAbs = p^2) := by
  have above (n : ℕ) : n ≠ 0 → z ∣ (n : GaussianInt) → ∃ p : ℕ, p.Prime ∧ z ∣ (p : GaussianInt) := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one => simp [hz.not_dvd_one]
    | prime p hp => exact fun _ h => ⟨p,hp,h⟩
    | mul a b ia ib =>
      intro hn h
      rw [Nat.cast_mul] at h
      rcases hz.dvd_or_dvd h with ha | hb
      exacts [ia (left_ne_zero_of_mul hn) ha, ib (right_ne_zero_of_mul hn) hb]
  have castNorm : (z.norm.natAbs : GaussianInt) = z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← Int.cast_natCast, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)]
  have nz : z.norm.natAbs ≠ 0 := by simpa [GaussianInt.norm_eq_zero] using hz.ne_zero
  obtain ⟨p,hp,w,hw⟩ := above _ nz (castNorm ▸ dvd_mul_right _ _)
  have hd : z.norm.natAbs ∣ p^2 := by
    refine ⟨w.norm.natAbs,?_⟩
    simpa only [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast, Zsqrtd.norm_mul, pow_two]
      using congrArg (fun v : GaussianInt => v.norm.natAbs) hw
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨p,hp,?_⟩
  interval_cases k
  · exact False.elim (hz.not_isUnit (Zsqrtd.norm_eq_one_iff.mp (by simpa using he)))
  · exact Or.inl (by simpa using he)
  · exact Or.inr he

theorem OMA.solution : type_of% @OMA.S_mo_126066.main := by
  let z : GaussianInt := ⟨68,55⟩
  let guards : List GaussianInt := [⟨64,55⟩,⟨72,55⟩,⟨68,53⟩,⟨68,57⟩,z]
  have check : ∀ q ∈ guards, q.norm.natAbs.Prime := by
    simp only [guards, List.forall_mem_cons, z]
    norm_num [Zsqrtd.norm]
  have primeGuard (q) (h : q∈guards) := prime_of_prime_norm (check q h)
  have box (w : ℝ × ℝ) : w ∈ dominance z ↔ within 64 72 53 57 w := by
    constructor
    · rintro ⟨l,r,b,t,hz,hw,avoid⟩
      have stop (x y : ℤ) (h : (⟨x,y⟩ : GaussianInt) ∈ guards) (ne : (⟨x,y⟩ : GaussianInt) ≠ z) :
          ¬ (l < (x:ℝ) ∧ (x:ℝ) < r ∧ b < (y:ℝ) ∧ (y:ℝ) < t) :=
        avoid _ (primeGuard _ h) ne
      have hL := stop 64 55 (by decide) (by decide)
      have hR := stop 72 55 (by decide) (by decide)
      have hB := stop 68 53 (by decide) (by decide)
      have hT := stop 68 57 (by decide) (by decide)
      norm_num [inside,point,within,z] at hz hw hL hR hB hT ⊢
      grind
    · intro hw
      refine ⟨64,72,53,57,by norm_num [inside,point,z], hw,?_⟩
      intro q hp ne hi
      change (64:ℝ) < q.re ∧ (q.re:ℝ) < 72 ∧ (53:ℝ) < q.im ∧ (q.im:ℝ) < 57 at hi
      have bounds : (64:ℤ) < q.re ∧ q.re < 72 ∧ (53:ℤ) < q.im ∧ q.im < 57 := by exact_mod_cast hi
      let i : Fin 7 := ⟨(q.re-65).toNat,by omega⟩
      let j : Fin 3 := ⟨(q.im-54).toNat,by omega⟩
      let coord (i : Fin 7) (j : Fin 3) : GaussianInt := ⟨65+i.val,54+j.val⟩
      have eq : coord i j=q := by apply Zsqrtd.ext <;> dsimp [coord,i,j] <;> omega
      have clear : ∀ i j, let N := (coord i j).norm.natAbs
          (N.Prime ∨ Nat.sqrt N ^ 2 = N) → coord i j = z := by
        intro a b
        fin_cases a <;> fin_cases b <;> norm_num [coord,z,Zsqrtd.norm]
      apply ne
      rw [← eq] at hp ⊢
      apply clear
      obtain ⟨p,hp,e|e⟩ := norm_of_prime hp
      · exact Or.inl (e ▸ hp)
      · exact Or.inr (by simp only [e,pow_two,Nat.sqrt_eq])
  refine ⟨z,by decide,by decide,primeGuard _ (by decide),?_,?_⟩ <;>
    intro w <;> rw [box,box] <;> norm_num [within,z] <;> grind
