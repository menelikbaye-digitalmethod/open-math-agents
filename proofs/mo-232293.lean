import OMAStatements.S_mo_232293
import Mathlib
open OMA.S_mo_232293

private theorem nilSwap {R : Type*} [Ring R] (x y : R) (h : IsNilpotent (x*y)) : IsNilpotent (y*x) := by
  obtain ⟨n, hn⟩ := h
  have eqn (m : ℕ) : (y*x)^(m+1) = y*(x*y)^m*x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ (y*x), ih, pow_succ (x*y)]; simp [mul_assoc]
  exact ⟨n+1, by simp [eqn, hn]⟩

private theorem chainMap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {a b : R} (h : Chain a b) : Chain (f a) (f b) := by
  induction h with
  | rel a b h => obtain ⟨x,y,rfl,rfl⟩ := h; exact .rel _ _ ⟨f x,f y,map_mul ..,map_mul ..⟩
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih jh => exact .trans _ _ _ ih jh

private theorem padMap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n : ℕ} (k : ℕ) (A : Mat R n) : f.mapMatrix (pad k A) = pad k (f.mapMatrix A) := by
  ext i j
  change f (pad k A i j) = pad k (f.mapMatrix A) i j
  simp [pad,apply_dite f,apply_ite f]

private def push {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : Classes R → Classes S := Quot.map (image f) (by
  intro a b h
  obtain ⟨k,ha,hb,h⟩ := h
  refine ⟨k,ha,hb,?_⟩
  simpa only [image,padMap] using chainMap f.mapMatrix h)

theorem OMA.solution : type_of% @OMA.S_mo_232293.main := by
  constructor
  · intro R _ a b h
    induction h with
    | rel a b h => obtain ⟨x,y,rfl,rfl⟩ := h; exact ⟨nilSwap x y,nilSwap y x⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih jh => exact ih.trans jh
  · refine ⟨@push, ?_, ?_, ?_⟩
    · intros; rfl
    · intro R _ a; induction a using Quot.inductionOn with | _ a => rfl
    · intro R S T _ _ _ f g a; induction a using Quot.inductionOn with | _ a => rfl
