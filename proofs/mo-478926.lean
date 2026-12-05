import OMAStatements.S_mo_478926
import Mathlib

open OMA.S_mo_478926

private def topN : TopologicalSpace ℕ := TopologicalSpace.induced (fun n : ℕ => decide (n = 0)) inferInstance

private lemma opzero : @IsOpen ℕ topN {0} := by
  refine ⟨{true}, trivial, ?_⟩
  ext n
  simp

private def ev : Set ℤ := {a | ∃ k : ℤ, a = 2*k}
private def fam : Set (Set ℤ) := {{0}} ∪ {s | ∃ a ∈ ev, s = {a, a+2}}
private lemma unFam : ⋃₀ fam = ev := by
  ext x
  constructor
  · rintro ⟨s, hs, hx⟩
    rcases hs with h | ⟨a, ⟨k,hk⟩, rfl⟩
    · have : s = {0} := h
      subst s
      have : x = 0 := hx
      exact ⟨0, by omega⟩
    · rcases hx with h | h
      · exact ⟨k, by change x = a at h; omega⟩
      · exact ⟨k+1, by change x = a+2 at h; omega⟩
  · intro hx
    exact ⟨{x,x+2}, Or.inr ⟨x,hx,rfl⟩, Or.inl rfl⟩

private lemma shift0 (s : Set ℤ) : trS 0 s = s := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [tr] using hy
  · intro hx
    exact ⟨x, hx, by simp [tr]⟩

private lemma familyFix (n : ℕ) : trF n fam = fam ↔ n = 0 := by
  constructor
  · intro h
    have hm : trS n {0} ∈ fam := h ▸ (Set.mem_image_of_mem (trS n) (show ({0} : Set ℤ) ∈ fam from Or.inl rfl) : trS n {0} ∈ trF n fam)
    rcases hm with h1 | ⟨a, _, ha⟩
    · change trS n {0} = {0} at h1
      simpa [trS,tr] using h1
    · simp [trS,tr] at ha
      have h₁ : a ∈ ({(n : ℤ)} : Set ℤ) := ha ▸ Or.inl rfl
      have h₂ : a+2 ∈ ({(n : ℤ)} : Set ℤ) := ha ▸ Or.inr rfl
      change a = _ at h₁
      change a+2 = _ at h₂
      omega
  · rintro rfl
    simp [trF,shift0]

private lemma memberFix (s : Set ℤ) (hs : s ∈ fam) (n : ℕ) : trS n s = s ↔ n = 0 := by
  refine ⟨?_, fun h => h ▸ shift0 s⟩
  intro h
  rcases hs with h1 | ⟨a, _, rfl⟩
  · change s = {0} at h1
    subst s
    simpa [trS,tr] using h
  · have hm : tr n (a+2) ∈ ({a,a+2} : Set ℤ) := h ▸ (Set.mem_image_of_mem (tr n) (Or.inr rfl : a+2 ∈ ({a,a+2} : Set ℤ)) : tr n (a+2) ∈ trS n {a,a+2})
    change (n : ℤ)+(a+2) = a ∨ (n : ℤ)+(a+2) = a+2 at hm
    omega

theorem OMA.solution : type_of% @OMA.S_mo_478926.main := by
  constructor
  · intro G _ _ _
    refine ⟨{H | IsOpen (H : Set G)}, ⟨isOpen_univ, ?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
    · intro H h K hHK
      change IsOpen (K : Set G)
      have he : (K : Set G) = ⋃ k : K, (Homeomorph.mulLeft (k : G)) '' (H : Set G) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_image]
        constructor
        · intro hx
          exact ⟨⟨x,hx⟩,1,H.one_mem,mul_one x⟩
        · rintro ⟨k,y,hy,rfl⟩
          exact K.mul_mem k.property (hHK hy)
      rw [he]
      exact isOpen_iUnion fun k => (Homeomorph.mulLeft (k : G)).isOpen_image.mpr h
    · intro H h K k
      exact IsOpen.inter h k
    · intro g H h
      exact IsOpen.preimage ((continuous_mul_const g⁻¹).comp (continuous_const_mul g)) h
  · refine ⟨topN, ?_⟩
    letI := topN
    constructor
    · constructor
      apply continuous_induced_rng.mpr
      have h : Continuous (fun n : ℕ => decide (n = 0)) := continuous_induced_dom
      have hh : Continuous (fun p : ℕ × ℕ => ((decide (p.1 = 0)), (decide (p.2 = 0))) : ℕ × ℕ → Bool × Bool) :=
        (h.comp continuous_fst).prodMk (h.comp continuous_snd)
      have ha : Continuous (fun p : Bool × Bool => p.1 && p.2) := continuous_of_discreteTopology
      refine (ha.comp hh).congr ?_
      intro p
      change (decide (p.1 = 0) && decide (p.2 = 0)) = decide (p.1 + p.2 = 0)
      simp [Nat.add_eq_zero_iff]
    · refine ⟨fam, ?_, ?_, ?_, ?_⟩
      · have he : {n : ℕ | trF n fam = fam} = {0} := by
          ext n
          simp [familyFix]
        rw [he]
        exact opzero
      · intro s hs
        have he : {n : ℕ | trS n s = s} = {0} := by
          ext n
          simp [memberFix s hs]
        rw [he]
        exact opzero
      · intro a
        have he : {n : ℕ | tr n a = a} = {0} := by
          ext n
          simp [tr]
        rw [he]
        exact opzero
      · rw [unFam]
        rintro ⟨u,_,hu⟩
        have h2 : trS 2 ev = ev := by
          ext x
          constructor
          · rintro ⟨a, ⟨k,hk⟩, rfl⟩
            exact ⟨k+1, by unfold tr; omega⟩
          · rintro ⟨k,hk⟩
            exact ⟨x-2, ⟨k-1,by omega⟩,by unfold tr; omega⟩
        have hm : 2 ∈ (fun n : ℕ => decide (n = 0)) ⁻¹' u := hu.symm ▸ h2
        have h1 : 1 ∈ (fun n : ℕ => decide (n = 0)) ⁻¹' u := hm
        have h1' : 1 ∈ {n : ℕ | trS n ev = ev} := hu ▸ h1
        change trS 1 ev = ev at h1'
        have hz : tr 1 0 ∈ ev := h1' ▸ (Set.mem_image_of_mem (tr 1) (show 0 ∈ ev from ⟨0, by norm_num⟩) : tr 1 0 ∈ trS 1 ev)
        obtain ⟨k,hk⟩ := hz
        unfold tr at hk
        omega
