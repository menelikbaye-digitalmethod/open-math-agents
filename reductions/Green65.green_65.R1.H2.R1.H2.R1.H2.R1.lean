import OMAReductions.R_Green65_green_65_R1_H2_R1_H2_R1
/-! Adapted from openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open Filter Finset
namespace OMA.R_Green65_green_65_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
  let H := 24; let T := 80
  let V := Fin (2*T+1) → Equiv.Perm (Fin H)
  let M (k u:ℕ):(q:ℕ) → [NeZero q] → ((V → ZMod q) → ℝ) → ℝ := fun q _ G =>
      ∑ S ∈ (univ:Finset (Fin (2*T+1))).powerset, let E := ({b // b ∉ S} → Equiv.Perm (Fin H)) × Fin ((H.factorial/2)^S.card)
      if S.card ≤ u ∧ k ≤ S.card then (q:ℝ)^(-(S.card:ℝ)/16) *
        univ.expect fun Y:E → ZMod q => univ.expect fun i:V → Fin ((H.factorial/2)^S.card) =>
        (∏ e ∈ (by classical exact if S.card ≤ T then univ.filter fun e:E × E =>
            T+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate H).card else ∅),
          (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
        Real.exp (1/2 * ∑ v, ∑ w, (∑ b ∈ S, ∑ π:{π:Fin H × Fin H // π.1 < π.2},
            if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
          if i v = i w then 1 else 0) *
        G fun v => Y (fun b => v b.1, i v)
      else 0
 ∀ᶠ P:ℕ in atTop, let m:=∏ q∈(range P).filter Nat.Prime,if q=2 then 8 else q
 ∃ s:V→ZMod m,∃ σ:ℝ,0<σ ∧ ∀ᶠ N:ℕ in atTop, ∀ B:Finset ℕ,(Icc P N).filter Nat.Prime⊆B → ∀ (h:∀j:B,P≤j.1 ∧ j.1.Prime),letI:∀j:B,NeZero j.1:=fun j=>⟨(h j).2.ne_zero⟩; let U (k n:ℕ)(f:V→ℕ→ℝ):=∑ z:∀j:B,V→ZMod j.1,(∏j,(M 0 k j.1 fun _=>1)⁻¹*M 0 k j.1 fun y=>if y=z j then 1 else 0)*∏v,∑ W∈univ.filter (fun W:Finset B=>∏j∈W,j.1≤⌊(n:ℝ)^(1/100000:ℝ)⌋₊),(n:ℝ)⁻¹*∑ l∈range n,f v l*∏j∈W,((if z j v-(l:ℕ)=0 then (j.1:ℝ) else 0)-1)
 let F (A:Finset ℕ)(_ :V)(l:ℕ):ℝ:=if l∈A then 1 else 0
 let G (A:Finset ℕ)(v:V)(l:ℕ):ℝ:=(m:ℝ)*(if (l:ZMod m)=s v then F A v l else 0)
 let ok (A:Finset ℕ)(n:ℕ):=A⊆range n ∧ ∀ x∈A,∀ y∈A,∀ t:ℕ,1≤t→y≠x+t^2
 ∀ A,ok A N → |U 80 N (G A)|≤(N:ℝ)^(-σ)
def H2 : Prop :=
  let H := 24; let T := 80
  let V := Fin (2*T+1) → Equiv.Perm (Fin H)
  let M (k u:ℕ):(q:ℕ) → [NeZero q] → ((V → ZMod q) → ℝ) → ℝ := fun q _ G =>
      ∑ S ∈ (univ:Finset (Fin (2*T+1))).powerset, let E := ({b // b ∉ S} → Equiv.Perm (Fin H)) × Fin ((H.factorial/2)^S.card)
      if S.card ≤ u ∧ k ≤ S.card then (q:ℝ)^(-(S.card:ℝ)/16) *
        univ.expect fun Y:E → ZMod q => univ.expect fun i:V → Fin ((H.factorial/2)^S.card) =>
        (∏ e ∈ (by classical exact if S.card ≤ T then univ.filter fun e:E × E =>
            T+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate H).card else ∅),
          (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
        Real.exp (1/2 * ∑ v, ∑ w, (∑ b ∈ S, ∑ π:{π:Fin H × Fin H // π.1 < π.2},
            if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
          if i v = i w then 1 else 0) *
        G fun v => Y (fun b => v b.1, i v)
      else 0
 ∀ᶠ P:ℕ in atTop, let m:=∏ q∈(range P).filter Nat.Prime,if q=2 then 8 else q
 ∀ s:V→ZMod m,∀ σ:ℝ,0<σ → ∃ a:ℝ,0<a ∧ ∀ᶠ N:ℕ in atTop, ∀ B:Finset ℕ,(Icc P N).filter Nat.Prime⊆B → ∀ (h:∀j:B,P≤j.1 ∧ j.1.Prime),letI:∀j:B,NeZero j.1:=fun j=>⟨(h j).2.ne_zero⟩; let U (k n:ℕ)(f:V→ℕ→ℝ):=∑ z:∀j:B,V→ZMod j.1,(∏j,(M 0 k j.1 fun _=>1)⁻¹*M 0 k j.1 fun y=>if y=z j then 1 else 0)*∏v,∑ W∈univ.filter (fun W:Finset B=>∏j∈W,j.1≤⌊(n:ℝ)^(1/100000:ℝ)⌋₊),(n:ℝ)⁻¹*∑ l∈range n,f v l*∏j∈W,((if z j v-(l:ℕ)=0 then (j.1:ℝ) else 0)-1)
 let F (A:Finset ℕ)(_ :V)(l:ℕ):ℝ:=if l∈A then 1 else 0
 let G (A:Finset ℕ)(v:V)(l:ℕ):ℝ:=(m:ℝ)*(if (l:ZMod m)=s v then F A v l else 0)
 let ok (A:Finset ℕ)(n:ℕ):=A⊆range n ∧ ∀ x∈A,∀ y∈A,∀ t:ℕ,1≤t→y≠x+t^2
 (∀j:B,(M 0 81 j.1 fun _=>1)⁻¹*M 81 81 j.1 (fun _=>1)≤1/(j.1:ℝ)^4) → ∀ D:ℝ,1≤D → (∀ n,1≤n→n<N→∀ A,ok A n→U 81 n (F A)≤D*(n:ℝ)^(-a)) → ∀ A,ok A N → |U 80 N (G A)|≤(N:ℝ)^(-σ) → U 81 N (F A)≤D*(N:ℝ)^(-a)
theorem main : H1 → H2 → OMA.R_Green65_green_65_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂
  filter_upwards [h₁,h₂] with P h₁ h₂
  obtain ⟨s,σ,hσ,hs⟩ := h₁
  obtain ⟨a,ha,ht⟩ := h₂ s σ hσ
  refine ⟨a,ha,?_⟩
  filter_upwards [hs,ht] with N hs ht
  intro D hD ih B hc hb hm A hA hf
  let h (j:B) := hb j j.2
  letI : ∀ j:B,NeZero j.1 := fun j => ⟨(h j).2.ne_zero⟩
  apply ht B hc h (fun j => hm j j.2) D hD _ A ⟨hA,hf⟩ (hs B hc h A ⟨hA,hf⟩)
  intro n hn hlt A hAn
  exact ih n hn hlt B (fun q hq => hc (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,(mem_Icc.mp (mem_filter.mp hq).1).2.trans hlt.le⟩,(mem_filter.mp hq).2⟩)) hb hm A hAn.1 hAn.2
end OMA.R_Green65_green_65_R1_H2_R1_H2_R1_H2_R1
