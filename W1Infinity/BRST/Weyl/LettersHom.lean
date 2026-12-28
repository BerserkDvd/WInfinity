module

public import W1Infinity.BRST.Weyl.LettersShift

import W1Infinity.BRST.Cohomology.SuperLie
import Mathlib.Algebra.CharP.Algebra

/-!
# Homomorphisms between algebras with letters

Let `D` and `D₁` be lists of operator products, and let `ρ` and `ρ₁` be representations for these lists on the same
space with the basis `m_j` (see `Letters`). Let `f : Voa D₁ → Voa D` be a homomorphism.

* `letterFam_hasOPE`: if the vectors `f(a)` act on the letters `m_j` by the representation `ρ₁`, then `f` extends to a
  homomorphism `Voa (D₁.extend ρ₁) → Voa (D.extend ρ)` that maps the letters to the letters (`letterLift`).
* `letterLift_mem_weyl`: this homomorphism maps the Weyl module `weyl ρ₁` to the Weyl module `weyl ρ`.
* `letterLift_letterShift`, `letterLift_weylProj`: it commutes with the shift and with the projections to the Weyl
  modules (see `LettersShift`).
* `letterLift_mem_weyl_iff`: if it is injective, then the image of a vector belongs to `weyl ρ` if and only if the
  vector belongs to `weyl ρ₁`.

*Proof of the last statement.* The homomorphism commutes with the operator that counts the letters and with the shift,
and the Weyl module is the kernel of the shift on the space of the vectors with one letter.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LinearOPE

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### The extension of a homomorphism -/

section Hom

variable {K G G₁ J : Type*} [CommRing K] [Algebra ℚ K] {D : LinearOPE K G} {D₁ : LinearOPE K G₁}

/-- The vectors `f(a)` for the generators `a` of `D₁`, together with the letters. -/
def letterFam (ρ : LetterRep D J) (f : VertexAlgHom K D₁.Voa D.Voa) : G₁ ⊕ J → (D.extend ρ).Voa :=
  Sum.elim (fun a => extendHom ρ (f (Voa.gen D₁ a))) (letterVec ρ)

/-- **Homomorphisms extend to the letters**, if the images `f(a)` of the generators act on them by the representation
`ρ₁`: the zero mode of `f(a)` maps `m_j` to `∑_i (ρ₁.act a j)_i m_i`, and the positive modes annihilate `m_j`. -/
theorem letterFam_hasOPE {ρ : LetterRep D J} {ρ₁ : LetterRep D₁ J} (hp : ρ₁.par = ρ.par)
    {f : VertexAlgHom K D₁.Voa D.Voa}
    (h0 : ∀ a j, prod (𝕜 := K) 0 (extendHom ρ (f (Voa.gen D₁ a))) (letterVec ρ j) = letterMap ρ (ρ₁.act a j))
    (h1 : ∀ a j (n : ℤ), 1 ≤ n → prod (𝕜 := K) n (extendHom ρ (f (Voa.gen D₁ a))) (letterVec ρ j) = 0) :
    HasOPE (D₁.extend ρ₁) (letterFam ρ f) := by
  have hD : HasOPE D₁ fun a => extendHom ρ (f (Voa.gen D₁ a)) := ((gen_hasOPE D₁).map f).map (extendHom ρ)
  have hE := gen_hasOPE (D.extend ρ)
  have hj : ∀ j, proj (𝕜 := K) (ρ₁.par j) (letterVec ρ j) = letterVec ρ j := fun j => by
    rw [hp]; exact hE.homog (.inr j)
  -- the combinations of the images of the generators
  have hl : ∀ l : G₁ →₀ K, Finsupp.linearCombination K (letterFam ρ f) (l.mapDomain .inl) =
      Finsupp.linearCombination K (fun a => extendHom ρ (f (Voa.gen D₁ a))) l := fun l =>
    Finsupp.linearCombination_mapDomain ..
  have hr : ∀ l : J →₀ K, Finsupp.linearCombination K (letterFam ρ f) (l.mapDomain .inr) = letterMap ρ l := fun l =>
    Finsupp.linearCombination_mapDomain ..
  -- the products in the other order
  have hsymm : ∀ j a (n : ℕ), prod (𝕜 := K) (n : ℤ) (letterVec ρ j) (extendHom ρ (f (Voa.gen D₁ a))) =
      if n = 0 then -(Parity.koszulSign K (D₁.par a) (ρ₁.par j) • letterMap ρ (ρ₁.act a j)) else 0 := fun j a n => by
    rw [← h0]
    exact Cohomology.simple_symm (hD.homog a) (hj j) (fun k hk => h1 a j k (by exact_mod_cast hk)) n
  have hz : ∀ x : (D.extend ρ).Voa, x + (0 : K) • vac (𝕜 := K) = x := fun x => by rw [zero_smul, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (a | j)
    · exact hD.homog a
    · exact hj j
  · rintro (a | i) (b | j)
    · rw [extend_lin_inl_inl, hl]; exact hD.zero a b
    · rw [extend_lin_inl_inr, hr]; exact (h0 a j).trans (hz _).symm
    · rw [extend_lin_inr_inl, map_smul, hr, neg_smul]
      exact (hsymm i b 0).trans (hz _).symm
    · rw [extend_lin_inr_inr, map_zero]
      exact (hE.zero (.inr i) (.inr j)).trans (by rw [extend_lin_inr_inr, map_zero]; rfl)
  · rintro (a | i) (b | j)
    · exact hD.one a b
    · exact (h1 a j 1 le_rfl).trans (zero_smul K _).symm
    · exact (hsymm i b 1).trans (zero_smul K _).symm
    · exact hE.one (.inr i) (.inr j)
  · rintro (a | i) (b | j) n hn
    · exact hD.ge_two a b n hn
    · exact h1 a j n (by omega)
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      exact (hsymm i b k).trans (ite_eq_right (by omega))
    · exact hE.ge_two (.inr i) (.inr j) n hn

variable {ρ : LetterRep D J} {ρ₁ : LetterRep D₁ J} {f : VertexAlgHom K D₁.Voa D.Voa}

/-- **The homomorphism with letters**: it extends `f`, and it maps the letters to the letters. -/
abbrev letterLift (hφ : HasOPE (D₁.extend ρ₁) (letterFam ρ f)) : VertexAlgHom K (D₁.extend ρ₁).Voa (D.extend ρ).Voa :=
  hφ.lift

variable (hφ : HasOPE (D₁.extend ρ₁) (letterFam ρ f))

/-- The homomorphism with letters extends `f`. -/
theorem letterLift_extendHom (v : D₁.Voa) : letterLift hφ (extendHom ρ₁ v) = extendHom ρ (f v) := by
  have e : (letterLift hφ).comp (extendHom ρ₁) = (extendHom ρ).comp f := Voa.hom_ext fun a => by
    change letterLift hφ (extendHom ρ₁ (Voa.gen D₁ a)) = extendHom ρ (f (Voa.gen D₁ a))
    rw [extendHom_gen, HasOPE.lift_gen]; rfl
  exact DFunLike.congr_fun e v

/-- The homomorphism with letters maps the letters to the letters. -/
theorem letterLift_letterVec (j : J) : letterLift hφ (letterVec ρ₁ j) = letterVec ρ j := hφ.lift_gen (.inr j)

/-- The homomorphism with letters maps a combination of the letters to the same combination of the letters. -/
theorem letterLift_letterMap (v : J →₀ K) : letterLift hφ (letterMap ρ₁ v) = letterMap ρ v := by
  rw [letterMap, map_linComb (letterLift hφ)]
  exact congrArg (fun F => Finsupp.linearCombination K F v) (funext fun j => letterLift_letterVec hφ j)

/-- The homomorphism with letters, applied to a mode of a field of `D₁`. -/
private theorem letterLift_op_inl (a : G₁) (m : ℤ) (v : (D₁.extend ρ₁).Voa) :
    letterLift hφ (Voa.op _ (.inl a) m v) = prod (𝕜 := K) m (extendHom ρ (f (Voa.gen D₁ a))) (letterLift hφ v) := by
  rw [← Voa.prod_gen, VertexAlgHom.map_prod, HasOPE.lift_gen]; rfl

/-- The homomorphism with letters, applied to a mode of a letter. -/
private theorem letterLift_op_inr (j : J) (m : ℤ) (v : (D₁.extend ρ₁).Voa) :
    letterLift hφ (Voa.op _ (.inr j) m v) = Voa.op _ (.inr j) m (letterLift hφ v) := by
  rw [← Voa.prod_gen, VertexAlgHom.map_prod, HasOPE.lift_gen, ← Voa.prod_gen]; rfl

/-- **The homomorphism with letters commutes with the shift.** -/
theorem letterLift_letterShift (v : (D₁.extend ρ₁).Voa) :
    letterLift hφ (letterShift ρ₁ v) = letterShift ρ (letterLift hφ v) := by
  refine Voa.linearMap_ext (f := (letterLift hφ).toLinearMap ∘ₗ letterShift ρ₁)
    (g := letterShift ρ ∘ₗ (letterLift hφ).toLinearMap) ?_ (fun a m v _ hv => ?_) v
  · change letterLift hφ (letterShift ρ₁ (Voa.vac _)) = letterShift ρ (letterLift hφ (Voa.vac _))
    rw [letterShift_vac, ← Voa.vac_eq, VertexAlgHom.map_vac, Voa.vac_eq, letterShift_vac]
  · have hv' : letterLift hφ (letterShift ρ₁ v) = letterShift ρ (letterLift hφ v) := hv
    change letterLift hφ (letterShift ρ₁ (Voa.op _ a m v)) = letterShift ρ (letterLift hφ (Voa.op _ a m v))
    rcases a with a | i
    · rw [letterShift_inl, letterLift_op_inl, letterLift_op_inl, hv', letterShift_prod_extendHom]
    · rw [letterShift_inr, letterLift_op_inr, letterLift_op_inr, hv', letterShift_inr]

/-- **The homomorphism with letters commutes with the projections to the Weyl modules.** -/
theorem letterLift_weylProj (k : ℕ) (v : (D₁.extend ρ₁).Voa) :
    letterLift hφ (weylProj ρ₁ k v) = weylProj ρ k (letterLift hφ v) := by
  have hS : ∀ (k : ℕ) v, letterLift hφ ((letterShift ρ₁ ^ k) v) = (letterShift ρ ^ k) (letterLift hφ v) := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      exact fun v => by rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, letterLift_letterShift, ih]
  have hT : ∀ (k : ℕ) v, letterLift hφ ((Voa.transl (D₁.extend ρ₁) ^ k) v) =
      (Voa.transl (D.extend ρ) ^ k) (letterLift hφ v) := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro v
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      exact (letterLift hφ).map_T _
  induction k with
  | zero => simp [weylProj]
  | succ k ih => rw [weylProj_succ, weylProj_succ, map_add, map_smul, ih, hT, hS]

/-- The homomorphism with letters preserves the number of letters. -/
theorem letterLift_mem_letterPart {k : ℕ} {v : (D₁.extend ρ₁).Voa} (hv : v ∈ letterPart ρ₁ k) :
    letterLift hφ v ∈ letterPart ρ k := by
  refine (Submodule.span_le (p := (letterPart ρ k).comap (letterLift hφ).toLinearMap)).mpr ?_ hv
  rintro _ ⟨l, rfl, rfl⟩
  change letterLift hφ (Voa.word _ l) ∈ letterPart ρ _
  clear hv
  induction l with
  | nil => rw [Voa.word_nil, ← Voa.vac_eq, VertexAlgHom.map_vac]; exact vac_mem_letterPart
  | cons x l ih =>
    obtain ⟨a | j, m⟩ := x
    · rw [Voa.word_cons, letterLift_op_inl, letterCount_cons_inl]; exact prod_extendHom_mem_letterPart _ m ih
    · rw [Voa.word_cons, letterLift_op_inr, letterCount_cons_inr]; exact op_inr_mem_letterPart j m ih

/-- The homomorphism with letters maps the Weyl module to the Weyl module. -/
theorem letterLift_mem_weyl {v : (D₁.extend ρ₁).Voa} (hv : v ∈ weyl ρ₁) : letterLift hφ v ∈ weyl ρ := by
  refine weyl_le ρ₁ (S := (weyl ρ).comap (letterLift hφ).toLinearMap) (fun j => ?_) (fun a m v _ hv => ?_) hv
  · change letterLift hφ (letterVec ρ₁ j) ∈ weyl ρ
    rw [letterLift_letterVec]; exact letterVec_mem_weyl ρ j
  · change letterLift hφ (Voa.op _ (.inl a) m v) ∈ weyl ρ
    rw [letterLift_op_inl]; exact prod_mem_weyl ρ _ m hv

end Hom

/-! ### Injective homomorphisms -/

section Injective

variable {K G G₁ J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {D₁ : LinearOPE K G₁} {ρ : LetterRep D J}
  {ρ₁ : LetterRep D₁ J} {f : VertexAlgHom K D₁.Voa D.Voa} (hφ : HasOPE (D₁.extend ρ₁) (letterFam ρ f))

/-- The operator that counts the letters commutes with the homomorphism with letters. -/
private theorem letterWeight_letterLift (v : (D₁.extend ρ₁).Voa) :
    (letterWeight ρ).energy (letterLift hφ v) = letterLift hφ ((letterWeight ρ₁).energy v) := by
  have : CharZero K := algebraRat.charZero K
  have h : ∀ {k : ℕ} {v : (D.extend ρ).Voa}, v ∈ letterPart ρ k → (letterWeight ρ).energy v = (k : K) • v :=
    fun hv => (letterWeight ρ).mem_wtSpace.mp (by rwa [← letterPart_eq_wtSpace])
  refine (letterWeight ρ₁).hom_energy (w' := letterWeight ρ) (letterLift hφ) rfl (fun a => ?_) v
  rw [HasOPE.lift_gen]
  rcases a with a | i
  · exact h (k := 0) (extendHom_mem_letterPart _)
  · exact h (k := 1) (weyl_le_oneLetter (letterVec_mem_weyl ρ i))

/-- **If the homomorphism with letters is injective**, then the image of a vector belongs to the Weyl module `weyl ρ` if
and only if the vector belongs to the Weyl module `weyl ρ₁`. -/
theorem letterLift_mem_weyl_iff (h : Function.Injective (letterLift hφ)) {v : (D₁.extend ρ₁).Voa} :
    letterLift hφ v ∈ weyl ρ ↔ v ∈ weyl ρ₁ := by
  have : CharZero K := algebraRat.charZero K
  refine ⟨fun hv => ?_, letterLift_mem_weyl hφ⟩
  rw [mem_weyl_iff, oneLetter, letterPart_eq_wtSpace, Weight.mem_wtSpace] at hv ⊢
  exact ⟨h (by rw [← letterWeight_letterLift, hv.1, map_smul]), h (by rw [letterLift_letterShift, hv.2, map_zero])⟩

end Injective

end W1Infinity.BRST.LinearOPE
