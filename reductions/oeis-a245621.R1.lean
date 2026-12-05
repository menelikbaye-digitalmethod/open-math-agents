import OMAStatements.S_oeis_a245621

/-! The sequence-theoretic reduction for Derek Orr's greedy cube averages.
Jacklarmer identified its cubic collision obstruction in the public research notes.
The arithmetic hypothesis below is proved in the accompanying elliptic-curve paper. -/

namespace GreedyCube
open OMA.S_oeis_a245621

private def evenValue (j : ℕ) : ℕ := 7*j^3+12*j^2+8*j+2

theorem increasing {i j : ℕ} (h : i<j) : evenValue i < evenValue j := by
  obtain ⟨d, rfl⟩ : ∃ d, j=i+1+d := ⟨j-(i+1),by omega⟩
  unfold evenValue
  ring_nf
  omega

theorem length_history (n : ℕ) : (history n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history,ih]

theorem least {l : List ℕ} {v : ℕ} (hu : v ∉ l)
    (hv : ∃ k, l.sum+v=(l.length+1)*k^3)
    (hm : ∀ w k : ℕ, w ∉ l → l.sum+w=(l.length+1)*k^3 → v ≤ w) :
    nextTerm l = v := by
  let S : Set ℕ := {w | w ∉ l ∧ ∃ k : ℕ, l.sum+w=(l.length+1)*k^3}
  have mem : v ∈ S := ⟨hu,hv⟩
  have hmemb := Nat.sInf_mem (s:=S) ⟨v,mem⟩
  obtain ⟨hw,k,hk⟩ := hmemb
  exact le_antisymm (Nat.sInf_le mem) (hm _ _ hw hk)

theorem too_small {k r : ℕ} (h : k<r) : (2*r+2)*k^3<(2*r+1)*r^3 := by
  obtain ⟨d,rfl⟩ : ∃ d, r=k+1+d := ⟨r-(k+1),by omega⟩
  ring_nf
  omega

theorem pair_steps (r : ℕ) (l : List ℕ) (hl : l.length=2*r+1)
    (hs : l.sum=(2*r+1)*r^3) (hlast : r^3 ∈ l)
    (hm : ∀ v ∈ l, (∃ j≤r, v=j^3) ∨ (∃ j<r, v=evenValue j))
    (nc : ∀ j k : ℕ, evenValue j ≠ k^3) :
    nextTerm l=evenValue r ∧ nextTerm (evenValue r::l)=(r+1)^3 := by
  have used : evenValue r ∉ l := by
    intro hv
    rcases hm _ hv with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
    · exact (nc _ _) he
    · have := increasing hj; omega
  have sumEven : l.sum+evenValue r=(2*r+2)*(r+1)^3 := by rw [hs]; unfold evenValue; ring
  have ev : nextTerm l=evenValue r := by
    apply least used ⟨r+1,by simpa [hl] using sumEven⟩
    intro w k hw he
    rw [hl] at he
    change l.sum + w = (2*r+2)*k^3 at he
    by_cases hk : r<k
    · have hle := Nat.mul_le_mul_left (2*r+2) (Nat.pow_le_pow_left (show r+1≤k from hk) 3)
      omega
    · by_cases heq : k=r
      · subst k
        have hprod : (2*r+2)*r^3=(2*r+1)*r^3+r^3 := by ring
        have : w=r^3 := by omega
        exact False.elim (hw (this ▸ hlast))
      · have hless := too_small (k:=k) (r:=r) (by omega)
        omega
  refine ⟨ev,?_⟩
  have newCube : (r+1)^3 ∉ evenValue r::l := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact nc _ _ h.symm
    rcases hm _ h with ⟨j,hj,he⟩ | ⟨j,_,he⟩
    · have := Nat.pow_lt_pow_left (show j<r+1 by omega) (by decide : (3:ℕ)≠0)
      omega
    · exact nc _ _ he.symm
  have sumNext : (evenValue r::l).sum=(2*r+2)*(r+1)^3 := by
    simpa [List.sum_cons,Nat.add_comm] using sumEven
  have lenNext : (evenValue r::l).length=2*r+2 := by simp [hl]
  apply least newCube ⟨r+1,by rw [sumNext,lenNext]; ring⟩
  intro w k _ he
  rw [lenNext,sumNext] at he
  by_cases hk : r<k
  · have hle := Nat.mul_le_mul_left (2*r+2+1) (Nat.pow_le_pow_left (show r+1≤k from hk) 3)
    have eq : (2*r+2+1)*(r+1)^3=(2*r+2)*(r+1)^3+(r+1)^3 := by ring
    omega
  · have hle := Nat.mul_le_mul_left (2*r+2+1) (Nat.pow_le_pow_left (show k≤r by omega) 3)
    have hlt : (2*r+2+1)*r^3 < (2*r+2)*(r+1)^3 := by ring_nf; omega
    omega

theorem history_pairs (nc : ∀ j k : ℕ, evenValue j ≠ k^3) (r : ℕ) :
    (history (2*r+1)).sum=(2*r+1)*r^3 ∧
    a (2*r+1)=r^3 ∧ r^3 ∈ history (2*r+1) ∧
    (∀ v ∈ history (2*r+1), (∃ j≤r, v=j^3) ∨ (∃ j<r, v=evenValue j)) := by
  induction r with
  | zero =>
    have hz : nextTerm []=0 := least (by simp) ⟨0,by decide⟩ (by intros; omega)
    simp [history, a, hz]
  | succ r ih =>
    obtain ⟨hs,_,hm,hc⟩ := ih
    have ⟨h1,h2⟩ := pair_steps r _ (length_history _) hs hm hc nc
    have hhist : history (2*(r+1)+1) = (r+1)^3 :: evenValue r :: history (2*r+1) := by
      rw [show 2*(r+1)+1=(2*r+1)+1+1 by omega, history, history, h1, h2]
    refine ⟨?_,?_,?_,?_⟩
    · rw [hhist,List.sum_cons,List.sum_cons,hs]
      unfold evenValue
      ring
    · change (history (2*(r+1)+1)).headD 0=(r+1)^3
      rw [hhist]; rfl
    · rw [hhist]; exact List.mem_cons_self
    · intro v hv
      rw [hhist] at hv
      rcases List.mem_cons.mp hv with he | hv
      · exact Or.inl ⟨r+1,by omega,he⟩
      rcases List.mem_cons.mp hv with he | hv
      · exact Or.inr ⟨r,by omega,he⟩
      rcases hc _ hv with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
      · exact Or.inl ⟨j,by omega,he⟩
      · exact Or.inr ⟨j,by omega,he⟩

theorem even_formula (nc : ∀ j k : ℕ, evenValue j ≠ k^3) (r : ℕ) :
    a (2*(r+1))=evenValue r := by
  obtain ⟨hs,_,hm,hc⟩ := history_pairs nc r
  have h := (pair_steps r _ (length_history _) hs hm hc nc).1
  change (history (2*(r+1))).headD 0=evenValue r
  rw [show 2*(r+1)=(2*r+1)+1 by omega, history]
  exact h

end GreedyCube


namespace OMA.R_oeis_a245621_R1
open OMA.S_oeis_a245621 GreedyCube

/-- The finite continued-fraction exclusion after shifting the numerator. -/
def H1 : Prop := ∀ u v : ℕ, 4 ≤ u → u % 7 = 4 → 0 < v →
    v ≤ 2 * 10^26 → Nat.Coprime u v → u^3+8*u+2 ≠ 49*v^3

/-- The global elliptic height and lattice bound on the original integral points. -/
def H2 : Prop := ∀ j k : ℕ, 7*j^3+12*j^2+8*j+2=k^3 → j+1 ≤ 10^26

theorem no_collision (h1 : H1) (h2 : H2) (j k : ℕ) : evenValue j ≠ k^3 := by
  intro h
  unfold evenValue at h
  have hb := h2 j k h
  let u := 7*j+4
  have he : u^3+8*u+2=49*k^3 := by rw [←h]; dsimp [u]; ring
  have hk : 0<k := by
    cases k with
    | zero => simp at h
    | succ k => omega
  have hkl : k<2*(j+1) := by
    by_contra! hc
    have hh := Nat.pow_le_pow_left hc 3
    rw [←h] at hh
    ring_nf at hh
    omega
  have hcop : Nat.Coprime u k := by
    by_contra hn
    obtain ⟨q,hq,hqu,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hu3 : q ∣ u^3 := dvd_trans hqu (dvd_pow_self u (by decide : 3≠0))
    have hk3 : q ∣ k^3 := dvd_trans hqk (dvd_pow_self k (by decide : 3≠0))
    have hq2 : q ∣ 2 := by
      apply (Nat.dvd_add_iff_right (dvd_add hu3 (dvd_mul_of_dvd_right hqu 8))).mpr
      rw [he]
      exact dvd_mul_of_dvd_right hk3 49
    have htwo : q=2 := (Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one
    subst q
    obtain ⟨a,ha⟩ := hqu
    obtain ⟨b,hbb⟩ := hqk
    rw [ha,hbb] at he
    ring_nf at he
    omega
  exact h1 u k (by dsimp [u]; omega) (by dsimp [u]; omega) hk (by omega) hcop he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245621.main := by
  intro h1 h2
  have hn := no_collision h1 h2
  have odd (j : ℕ) := (history_pairs hn j).2.1
  have even (j : ℕ) := even_formula hn j
  refine ⟨odd,?_,?_⟩
  · intro j hj
    obtain ⟨r,rfl⟩ : ∃ r, j=r+1 := ⟨j-1,by omega⟩
    rw [even]
    unfold evenValue
    push_cast
    ring
  · intro n hn'
    have halves : (∃ j, n=2*(j+4)+1) ∨ (∃ j, n=2*((j+4)+1)) := by
      by_cases h : n%2=1
      · exact Or.inl ⟨n/2-4,by omega⟩
      · exact Or.inr ⟨n/2-5,by omega⟩
    rcases halves with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [odd]
      rw [show (2*(j+4)+1)-2=2*(j+3)+1 by omega, odd]
      rw [show (2*(j+4)+1)-4=2*(j+2)+1 by omega, odd]
      rw [show (2*(j+4)+1)-6=2*(j+1)+1 by omega, odd]
      rw [show (2*(j+4)+1)-8=2*j+1 by omega, odd]
      push_cast
      ring
    · rw [even]
      rw [show (2*((j+4)+1))-2=2*((j+3)+1) by omega, even]
      rw [show (2*((j+4)+1))-4=2*((j+2)+1) by omega, even]
      rw [show (2*((j+4)+1))-6=2*((j+1)+1) by omega, even]
      rw [show (2*((j+4)+1))-8=2*(j+1) by omega, even]
      unfold evenValue
      push_cast
      ring

end OMA.R_oeis_a245621_R1
