module

public import W1Infinity.BRST.LineOperators.Spaces.GaugeCoefficients
public import W1Infinity.BRST.Representations.GlAddStr
public import W1Infinity.BRST.SpectralFlow.Modules.Flows
public import W1Infinity.BRST.Weyl.UniversalProperty

import W1Infinity.BRST.GlLie

/-!
# Weyl modules and characters

Let `𝔤` be a Lie superalgebra with the currents `a(z)`, and let `ρ` be a representation of `𝔤` with the basis vectors
`m_j`. Let `χ` be a character of `𝔤`, that is, a linear function that vanishes on brackets and on odd elements. In the
representation `ρ' = ρ ⊗ χ` an element `a` acts by `ρ(a) + χ(a)`. If one subtracts the number `χ(a)` from the zero modes
of the currents, then the commutation relations of the modes do not change. With the new modes the Weyl module of `ρ'`
is isomorphic to the Weyl module of `ρ`.

* `IsCharacterTwist ρ ρ' χ`: the representation `ρ'` is `ρ ⊗ χ` for a character `χ`.
* `weylShift`: **the isomorphism `τ` from the Weyl module of `ρ` to the Weyl module of `ρ ⊗ χ`.** It maps every letter
  `m_j` to the letter `m_j` (`weylShift_letterVec`), and on the Weyl module it satisfies

      τ(a₍ₙ₎v) = a₍ₙ₎τ(v) - χ(a) δ_{n,0} τ(v)        (`weylShift_op`).

  It maps the Weyl module of `ρ` bijectively to the Weyl module of `ρ ⊗ χ` (`weylShift_mem`, `eq_zero_of_weylShift`,
  `exists_weylShift_eq`), and it preserves the parities (`weylShift_signTwist`).
* `auxShift Ψ μ t`: the case of the auxiliary affine algebra `V^{1-Ψ}(𝔤𝔩(M|L))` of the BRST reduction. The character is
  `t · str`, a multiple of the supertrace, and `ρ'` is the representation `μ.addStr t`.

The map `τ` is defined as a linear map on the whole algebra with the letters `m_j`, but the formula holds only on the
Weyl module.

*Proof.* The operators `a₍ₙ₎ - χ(a) δ_{n,0}` on the algebra with the letters of `ρ'` define a module over the affine
algebra, the spectral flow by the character `-χ`. In this module the zero modes of the currents act on the letters by
`ρ`, and the positive modes annihilate them. So `τ` exists by the universal property of the Weyl module
(`exists_weylLift`). The same construction with the character `-χ` gives a map in the opposite direction. The
composition of the two maps is the identity on the letters and commutes with the creation modes, so it is the identity
on the Weyl module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (VertexSuperModule signTwist signTwist_of_homog signTwist_prod)

/-! ### The tensor product with a character -/

section Character

variable {R G J : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G}

/-- **The representation `ρ'` is `ρ ⊗ χ` for a character `χ`**: every generator `a` acts by `ρ(a) + χ(a)`, and the basis
vectors have the same parities. The numbers `χ(a)` vanish on the simple poles of the operator products and on the odd
generators. -/
structure IsCharacterTwist (ρ ρ' : LetterRep D J) (χ : G → R) : Prop where
  /-- The function `χ` vanishes on the simple poles of the operator products. -/
  lin : ∀ a b, Finsupp.linearCombination R χ (D.lin a b) = 0
  /-- The function `χ` vanishes on the odd generators. -/
  odd : ∀ a, D.par a = Parity.odd → χ a = 0
  /-- The basis vectors have the same parities. -/
  par : ρ'.par = ρ.par
  /-- The generator `a` acts by `ρ(a) + χ(a)`. -/
  act : ∀ a j, ρ'.act a j = ρ.act a j + χ a • Finsupp.single j 1

variable {ρ ρ' : LetterRep D J} {χ : G → R}

omit [Algebra ℚ R] in
/-- If `ρ' = ρ ⊗ χ`, then `ρ = ρ' ⊗ (-χ)`. -/
theorem IsCharacterTwist.symm (h : IsCharacterTwist ρ ρ' χ) : IsCharacterTwist ρ' ρ fun a => -χ a where
  lin a b := by
    have h1 := map_linComb (LinearMap.lsmul R R (-1)) χ (D.lin a b)
    simp only [LinearMap.lsmul_apply, smul_eq_mul, neg_one_mul] at h1
    rw [← h1, h.lin, neg_zero]
  odd a ha := by rw [h.odd a ha, neg_zero]
  par := h.par.symm
  act a j := by rw [h.act, neg_smul, add_neg_cancel_right]

/-- **The existence of the map `τ`** from the Weyl module of `ρ` to the Weyl module of `ρ ⊗ χ`, see `weylShift`. -/
theorem exists_weylShift (hD : IsLie D) (h : IsCharacterTwist ρ ρ' χ) :
    ∃ τ : (D.extend ρ).Voa →ₗ[R] (D.extend ρ').Voa, (∀ j, τ (letterVec ρ j) = letterVec ρ' j) ∧
      ∀ a n, ∀ v ∈ weyl ρ, τ (Voa.op _ (.inl a) n v) =
        Voa.op _ (.inl a) n (τ v) - if n = 0 then χ a • τ v else 0 := by
  -- the flow of the algebra with the letters of `ρ'` by the character `-χ`
  have hS : ∀ (n : ℤ) a v, ((LinearOPE.Flow.ofCharacter _ h.symm.lin h.symm.odd).module
      (VertexSuperModule.ofHom (extendHom ρ'))).act n (Voa.gen D a) v =
        Voa.op _ (.inl a) n v - if n = 0 then χ a • v else 0 := fun n a v => by
    rw [LinearOPE.Flow.module_gen, VertexSuperModule.ofHom_act, extendHom_gen, Voa.prod_gen, sub_eq_add_neg]
    refine congrArg₂ _ (congrArg (fun k => Voa.op _ (.inl a) k v) (add_zero n)) ?_
    split_ifs
    · exact neg_smul _ _
    · exact neg_zero.symm
  obtain ⟨τ, h1, h2⟩ := exists_weylLift hD ρ _ (letterVec ρ') (fun a j => by
    rw [hS, op_letterVec_zero, h.act, ite_eq_left rfl, map_add, map_smul, letterMap_single, add_sub_cancel_right]
    rfl) fun a j n => by rw [hS, op_letterVec_pos ρ' a j (by omega), ite_eq_right (by omega), sub_zero]
  refine ⟨τ, h1, fun a n v hv => ?_⟩
  have h3 := h2 (Voa.gen D a) n v hv
  rwa [extendHom_gen, Voa.prod_gen, hS] at h3

/-- **The map `τ` from the Weyl module of `ρ` to the Weyl module of `ρ ⊗ χ`** for a character `χ`. It maps every letter
`m_j` to the letter `m_j`, and it transforms the modes `a₍ₙ₎` into `a₍ₙ₎ - χ(a) δ_{n,0}`. -/
def weylShift (hD : IsLie D) (h : IsCharacterTwist ρ ρ' χ) : (D.extend ρ).Voa →ₗ[R] (D.extend ρ').Voa :=
  (exists_weylShift hD h).choose

variable (hD : IsLie D) (h : IsCharacterTwist ρ ρ' χ)

/-- The map `τ` maps the letter `m_j` to the letter `m_j`. -/
theorem weylShift_letterVec (j : J) : weylShift hD h (letterVec ρ j) = letterVec ρ' j :=
  (exists_weylShift hD h).choose_spec.1 j

/-- **The formula** `τ(a₍ₙ₎v) = a₍ₙ₎τ(v) - χ(a) δ_{n,0} τ(v)` for the vectors `v` of the Weyl module. -/
theorem weylShift_op (a : G) (n : ℤ) {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) :
    weylShift hD h (Voa.op _ (.inl a) n v) = Voa.op _ (.inl a) n (weylShift hD h v) -
      if n = 0 then χ a • weylShift hD h v else 0 := (exists_weylShift hD h).choose_spec.2 a n v hv

/-- The map `τ` commutes with the creation modes. -/
private theorem weylShift_op_neg (a : G) {n : ℤ} (hn : n < 0) {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) :
    weylShift hD h (Voa.op _ (.inl a) n v) = Voa.op _ (.inl a) n (weylShift hD h v) := by
  rw [weylShift_op hD h a n hv, ite_eq_right hn.ne, sub_zero]

/-- Induction for the Weyl module: a subspace that contains the letters contains the Weyl module, if it contains with a
vector `v` of the Weyl module also the vectors `a₍ₙ₎v`, `n < 0`. -/
private theorem weyl_le_of {P : Submodule R (D.extend ρ).Voa} (h0 : ∀ j, letterVec ρ j ∈ P)
    (hP : ∀ a n v, n < 0 → v ∈ weyl ρ → v ∈ P → Voa.op _ (.inl a) n v ∈ P) : weyl ρ ≤ P :=
  (weyl_le ρ (S := weyl ρ ⊓ P) (fun j => ⟨letterVec_mem_weyl ρ j, h0 j⟩)
    fun a n v hn hv => ⟨op_mem_weyl ρ a n hv.1, hP a n v hn hv.1 hv.2⟩).trans inf_le_right

/-- The map `τ` maps the Weyl module of `ρ` to the Weyl module of `ρ ⊗ χ`. -/
theorem weylShift_mem {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) : weylShift hD h v ∈ weyl ρ' := by
  refine (weyl_le_of (P := (weyl ρ').comap (weylShift hD h)) (fun j => ?_) (fun a n v hn hv h1 => ?_) hv :)
  · rw [Submodule.mem_comap, weylShift_letterVec]; exact letterVec_mem_weyl ρ' j
  · rw [Submodule.mem_comap, weylShift_op_neg hD h a hn hv]; exact op_mem_weyl ρ' a n h1

/-- **The maps for the characters `χ` and `-χ` are inverse to each other** on the Weyl modules. -/
theorem weylShift_weylShift {χ' : G → R} (h' : IsCharacterTwist ρ' ρ χ') {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) :
    weylShift hD h' (weylShift hD h v) = v := by
  refine LinearMap.mem_eqLocus.mp (weyl_le_of (P := LinearMap.eqLocus (weylShift hD h' ∘ₗ weylShift hD h) LinearMap.id)
    (fun j => ?_) (fun a n v hn hv h1 => ?_) hv)
  · change weylShift hD h' (weylShift hD h (letterVec ρ j)) = letterVec ρ j
    rw [weylShift_letterVec, weylShift_letterVec]
  · have h1' : weylShift hD h' (weylShift hD h v) = v := h1
    change weylShift hD h' (weylShift hD h (Voa.op _ (.inl a) n v)) = Voa.op _ (.inl a) n v
    rw [weylShift_op_neg hD h a hn hv, weylShift_op_neg hD h' a hn (weylShift_mem hD h hv), h1']

/-- The map `τ` is injective on the Weyl module. -/
theorem eq_zero_of_weylShift {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) (h0 : weylShift hD h v = 0) : v = 0 := by
  rw [← weylShift_weylShift hD h h.symm hv, h0, map_zero]

/-- The map `τ` maps the Weyl module of `ρ` onto the Weyl module of `ρ ⊗ χ`. -/
theorem exists_weylShift_eq {w : (D.extend ρ').Voa} (hw : w ∈ weyl ρ') : ∃ v ∈ weyl ρ, weylShift hD h v = w :=
  ⟨_, weylShift_mem hD h.symm hw, weylShift_weylShift hD h.symm h hw⟩

end Character

section Field

variable {K G J : Type*} [Field K] [Algebra ℚ K] {D : LinearOPE K G} {ρ ρ' : LetterRep D J} {χ : G → K} (hD : IsLie D)
  (h : IsCharacterTwist ρ ρ' χ)

/-- The map `τ` commutes with the operators `v ↦ (-1)^{q|v|}v`. -/
theorem weylShift_signTwist (q : Parity) {v : (D.extend ρ).Voa} (hv : v ∈ weyl ρ) :
    weylShift hD h (signTwist (𝕜 := K) q v) = signTwist (𝕜 := K) q (weylShift hD h v) := by
  refine LinearMap.mem_eqLocus.mp (weyl_le_of (P := LinearMap.eqLocus (weylShift hD h ∘ₗ signTwist (𝕜 := K) q)
    (signTwist (𝕜 := K) q ∘ₗ weylShift hD h)) (fun j => ?_) (fun a n v hn hv h1 => ?_) hv)
  · change weylShift hD h (signTwist (𝕜 := K) q (letterVec ρ j)) = signTwist (𝕜 := K) q (weylShift hD h (letterVec ρ j))
    rw [weylShift_letterVec, signTwist_of_homog q (letterVec_homog ρ j), signTwist_of_homog q (letterVec_homog ρ' j),
      map_smul, weylShift_letterVec, h.par]
  · have h1' : weylShift hD h (signTwist (𝕜 := K) q v) = signTwist (𝕜 := K) q (weylShift hD h v) := h1
    change weylShift hD h (signTwist (𝕜 := K) q (Voa.op _ (.inl a) n v)) =
      signTwist (𝕜 := K) q (weylShift hD h (Voa.op _ (.inl a) n v))
    rw [weylShift_op_neg hD h a hn hv, ← Voa.prod_gen, ← Voa.prod_gen,
      signTwist_prod q (Voa.gen_homog (D.extend ρ) (.inl a)), signTwist_prod q (Voa.gen_homog (D.extend ρ') (.inl a)),
      Voa.prod_gen, Voa.prod_gen, map_smul, weylShift_op_neg hD h a hn
        (signTwist_mem (fun q _ hv => proj_mem_weyl ρ q hv) q hv), h1']
    rfl

end Field

/-! ### The Weyl modules of `𝔤𝔩(M|L)` -/

section Gl

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {J : Type*}

omit [Algebra ℚ K] [Fintype I] in
/-- The representation `μ.addStr t` is the representation `μ ⊗ (t · str)`, where `str` is the supertrace. -/
theorem GlRep.isCharacterTwist_addStr (μ : GlRep K p J) (t : ℤ) (α β : K) :
    IsCharacterTwist (μ.letters α β) ((μ.addStr t).letters α β) fun x => (t : K) * strace p x where
  lin x y := by
    refine (map_linComb (LinearMap.mulLeft K (t : K)) (strace p) (glBracket p x y)).symm.trans ?_
    rw [strace_glBracket, map_zero]
  odd x hx := by
    change p x.1 + p x.2 = _ at hx
    rw [strace, ite_eq_right fun h => by rw [h, Parity.add_self] at hx; exact absurd hx (by decide), mul_zero]
  par := rfl
  act := μ.addStr_act t

variable (Ψ : K) (μ : GlRep K p J) (t : ℤ)

/-- **The map from the Weyl module `V^{1-Ψ}_μ` to the Weyl module of `μ ⊗ (t · str)`**, for the auxiliary affine algebra
of the BRST reduction. It maps every letter `m_j` to the letter `m_j`, and it transforms the modes `Y_x₍ₙ₎` of the
currents into `Y_x₍ₙ₎ - t str(E_x) δ_{n,0}` (`auxShift_currents`). -/
def auxShift : AuxExt Ψ μ →ₗ[K] AuxExt Ψ (μ.addStr t) :=
  weylShift (glOPE_isLie p _ _) (μ.isCharacterTwist_addStr t (1 - Ψ - sdim K p) 1)

/-- The map sends the letter `m_j` to the letter `m_j`. -/
theorem auxShift_letterVec (j : J) : auxShift Ψ μ t (letterVec (μ.letters (1 - Ψ - sdim K p) 1) j) =
    letterVec ((μ.addStr t).letters (1 - Ψ - sdim K p) 1) j := weylShift_letterVec _ _ j

/-- **The modes of the currents**: `τ(Y_x₍ₙ₎v) = Y_x₍ₙ₎τ(v) - t str(E_x) δ_{n,0} τ(v)` for the vectors `v` of the Weyl
module `V^{1-Ψ}_μ`. -/
theorem auxShift_currents (x : I × I) (n : ℤ) {v : AuxExt Ψ μ} (hv : v ∈ μ.weylModule (1 - Ψ)) :
    auxShift Ψ μ t (prod (𝕜 := K) n ((auxExtCurrents Ψ μ).X x) v) =
      prod (𝕜 := K) n ((auxExtCurrents Ψ (μ.addStr t)).X x) (auxShift Ψ μ t v) -
        if n = 0 ∧ x.1 = x.2 then ((t : K) * sgn K (p x.1)) • auxShift Ψ μ t v else 0 := by
  rw [auxExtCurrents_prod, auxExtCurrents_prod]
  refine (weylShift_op _ _ x n hv).trans (congrArg _ ?_)
  by_cases hn : n = 0 <;> by_cases hx : x.1 = x.2 <;> simp [hn, hx, strace, auxShift]

/-- The map commutes with the operators `v ↦ (-1)^{q|v|}v` on the Weyl module. -/
theorem auxShift_signTwist (q : Parity) {v : AuxExt Ψ μ} (hv : v ∈ μ.weylModule (1 - Ψ)) :
    auxShift Ψ μ t (signTwist (𝕜 := K) q v) = signTwist (𝕜 := K) q (auxShift Ψ μ t v) := weylShift_signTwist _ _ q hv

/-- The image of the Weyl module `V^{1-Ψ}_μ` is contained in the Weyl module of `μ ⊗ (t · str)`. -/
theorem auxShift_mem {v : AuxExt Ψ μ} (hv : v ∈ μ.weylModule (1 - Ψ)) :
    auxShift Ψ μ t v ∈ (μ.addStr t).weylModule (1 - Ψ) := weylShift_mem _ _ hv

/-- The map is injective on the Weyl module `V^{1-Ψ}_μ`. -/
theorem eq_zero_of_auxShift {v : AuxExt Ψ μ} (hv : v ∈ μ.weylModule (1 - Ψ)) (h : auxShift Ψ μ t v = 0) : v = 0 :=
  eq_zero_of_weylShift _ _ hv h

/-- The image of the Weyl module `V^{1-Ψ}_μ` is the Weyl module of `μ ⊗ (t · str)`. -/
theorem exists_auxShift_eq {w : AuxExt Ψ (μ.addStr t)} (hw : w ∈ (μ.addStr t).weylModule (1 - Ψ)) :
    ∃ v ∈ μ.weylModule (1 - Ψ), auxShift Ψ μ t v = w := exists_weylShift_eq _ _ hw

end Gl

end W1Infinity.BRST
