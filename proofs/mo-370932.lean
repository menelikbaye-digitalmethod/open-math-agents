import OMAStatements.S_mo_370932
import Mathlib

open OMA.S_mo_370932

private theorem generated {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
    (e : Log R 1 ≃* Log R r) (he : ∀ x, alpha (e x) = alpha x) :
    ∃ v : Fin r → ℕ, ∀ w : Fin r → ℕ, ∃ n : ℕ, ∀ i, w i = n * v i := by
  let g : Log R 1 := (1, Multiplicative.ofAdd (fun _ => 1))
  refine ⟨(e g).2.toAdd, ?_⟩
  intro w
  obtain ⟨⟨u, a⟩, ha⟩ := e.surjective ((1, Multiplicative.ofAdd w) : Log R r)
  let b : Log R 1 := (u, 1)
  have hb : (e b).2.toAdd = 0 := by
    by_contra hn
    have hh := he b
    simp [alpha, hn, b] at hh
    exact (Units.ne_zero u) hh.symm
  let n := a.toAdd 0
  have hx : (u, a) = b * g ^ n := by
    apply Prod.ext
    · simp [b, g]
    · change a.toAdd = (fun _ => 0) + n • (fun _ : Fin 1 => 1)
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      simp [hj, n, nsmul_eq_mul]
  refine ⟨n, fun i => ?_⟩
  rw [hx, map_mul, map_pow] at ha
  have hi := congrArg (fun z : Log R r => z.2.toAdd i) ha
  change (e b).2.toAdd i + n • (e g).2.toAdd i = w i at hi
  simpa [hb, nsmul_eq_mul] using hi.symm

theorem OMA.solution : type_of% @OMA.S_mo_370932.main := by
  intro R _ _ r hr
  constructor
  · rintro ⟨e, he⟩
    by_contra hn
    let i : Fin r := ⟨0, hr⟩
    let j : Fin r := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i,j]
    obtain ⟨v,hv⟩ := generated e he
    obtain ⟨n, h⟩ := hv (fun k => if k = i then 1 else 0)
    obtain ⟨m, h'⟩ := hv (fun k => if k = j then 1 else 0)
    have h1 := h i
    have h2 := h j
    have h3 := h' j
    have h2zero : n * v j = 0 := by simpa [Ne.symm hij] using h2
    have hvj : v j ≠ 0 := by
      intro hz
      simp [hz] at h3
    have hnzero : n = 0 := (Nat.mul_eq_zero.mp h2zero).resolve_right hvj
    have hone := h1
    simp [hnzero] at hone
  · rintro rfl
    exact ⟨MulEquiv.refl _, fun _ => rfl⟩
