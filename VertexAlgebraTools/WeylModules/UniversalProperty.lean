module

public import VertexAlgebraTools.Modules.SuperGenerators
public import VertexAlgebraTools.LeadingTerms.CreationOperators
public import VertexAlgebraTools.WeylModules.Definition

import Mathlib.Tactic.Module

/-!
# The universal property of the Weyl module

Let `D` be a list of linear operator products that satisfies the Jacobi identity, for example the one of the currents of
a Lie superalgebra `𝔤`, and let `ρ` be a representation of the Lie superalgebra of its simple poles with the basis
vectors `m_j`. The Weyl module `weyl ρ` is the subspace of the algebra `Voa (D.extend ρ)` with the letters `m_j` that is
spanned by the vectors `a₁₍ₘ₁₎ ⋯ aᵣ₍ₘᵣ₎m_j` with `mᵢ < 0`. It is the module over `Voa D` that is induced from `ρ`. This
file contains the constructions of linear maps on the Weyl module. The corresponding statement for the vacuum module
`Voa D` is `exists_bracketLift`.

* `exists_weylLift_creation`: **linear maps on the Weyl module.** Let `t a m`, `m < 0`, be operators on a space `M` with
  the commutation relations of the creation modes `a₍ₘ₎`, and let `F_j` be arbitrary vectors of `M`. Then there is a
  linear map `L : Voa (D.extend ρ) → M` with `L(m_j) = F_j` and with `L(a₍ₘ₎v) = t a m (L v)` for `m < 0`. Nothing is
  assumed about the modes `a₍ₘ₎`, `m ≥ 0`.
* `exists_weylLift`: **the universal property.** Let `M` be a module over `Voa D` (`VertexSuperModule`), and let `F_j`
  be vectors of `M` on which the zero modes of the generators act by the representation `ρ` and which are annihilated by
  the positive modes. Then there is a linear map `L : Voa (D.extend ρ) → M` with `L(m_j) = F_j` that commutes on the
  Weyl module with the modes of all elements of `Voa D`.

In the last statement `M` can be any module. It does not have to be a vertex superalgebra on which `Voa D` acts through
a homomorphism. For example `M` can be a spectral flow of a module (`Modules.SpectralFlow`).

*Proofs.* For the first statement apply `exists_bracketLift` to the algebra with letters and to the space of the pairs
`(f, v)`, where `v ∈ M` and `f` is a linear operator on `M`. A generator `a₍ₘ₎` maps `(f, v)` to `(t a m ∘ f, t a m v)`,
the letter `m_j₍₋₁₎` maps `(f, v)` to `(0, f(F_j))`, and the modes `m_j₍ₙ₎`, `n ≤ -2`, act by zero. The operators for
`a₍ₘ₎` and `m_j₍₋₁₎` commute, as they should, because the bracket is a combination of letters with a mode `n ≤ -2`. (For
the signs one uses two operators `f`, one for every parity of the letters.) The second component of the linear map with
`|0⟩ ↦ (1, 0)` is the map `L`.

In the second statement the map `L` commutes with the creation modes by construction. The nonnegative modes can be moved
to the right end of a word with the commutation relations, which are the same in both modules, and there they act by `ρ`
or by zero.

*Source.* For vertex operator algebras the corresponding theorem is Theorem 6.2 of Dong, Li and Mason, *Twisted
representations of vertex operator algebras*, arXiv:q-alg/9509005v1, in the untwisted case. For affine Lie algebras see
H. Li, arXiv:hep-th/9406185v1, Theorem 4.3.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {R G J M : Type*} [CommRing R] {D : LinearOPE R G} [AddCommGroup M] [Module R M]

/-! ### The operators on pairs -/

/-- The operators on `End(M)² × M` that belong to the creation operators of `Voa (D.extend ρ)`. The generator `a₍ₘ₎`
maps `((f_r)_r, v)` to `(((-1)^{|a|r} t a m ∘ f_r)_r, t a m v)`. The letter `m_j₍₋₁₎` maps it to `(0, f_{|j|}(F_j))`,
and the other modes of the letters act by zero. -/
private def liftOp (ρ : LetterRep D J) (t : G → ℤ → Module.End R M) (F : J → M) :
    G ⊕ J → ℤ → Module.End R ((Parity → Module.End R M) × M)
  | .inl a, m => LinearMap.prodMap (LinearMap.pi fun r => Parity.koszulSign R (D.par a) r •
      (LinearMap.mulLeft R (t a m) ∘ₗ LinearMap.proj r)) (t a m)
  | .inr j, m => if m = -1 then LinearMap.inr R _ M ∘ₗ LinearMap.applyₗ (F j) ∘ₗ LinearMap.proj (ρ.par j) ∘ₗ
      LinearMap.fst R _ M else 0

section Relations

variable (ρ : LetterRep D J) (t : G → ℤ → Module.End R M) (F : J → M)

private theorem liftOp_inl (a : G) (m : ℤ) (w : (Parity → Module.End R M) × M) :
    liftOp ρ t F (.inl a) m w = (fun r => Parity.koszulSign R (D.par a) r • (t a m * w.1 r), t a m w.2) := rfl

private theorem liftOp_inr (j : J) (w : (Parity → Module.End R M) × M) :
    liftOp ρ t F (.inr j) (-1) w = (0, w.1 (ρ.par j) (F j)) := rfl

private theorem liftOp_inr_ne (j : J) {m : ℤ} (hm : m ≠ -1) (w : (Parity → Module.End R M) × M) :
    liftOp ρ t F (.inr j) m w = 0 := by
  rw [liftOp, ite_eq_right hm, LinearMap.zero_apply]

variable {t} (ht : ∀ a b m n, m < 0 → n < 0 → ∀ v, t a m (t b n v) = D.sg a b • t b n (t a m v) +
  Finsupp.linearCombination R (fun c => t c (m + n) v) (D.lin a b))
include ht

/-- These operators satisfy the commutation relations of the creation operators of `Voa (D.extend ρ)`. -/
private theorem liftOp_comm (x y : G ⊕ J) (m n : ℤ) (hm : m < 0) (hn : n < 0) (w : (Parity → Module.End R M) × M) :
    liftOp ρ t F x m (liftOp ρ t F y n w) = (D.extend ρ).sg x y • liftOp ρ t F y n (liftOp ρ t F x m w) +
      Finsupp.linearCombination R (fun c => liftOp ρ t F c (m + n) w) ((D.extend ρ).lin x y) := by
  -- the modes of the letters with an index less than `-1` are zero
  have h0 : ∀ l : J →₀ R, Finsupp.linearCombination R (fun c => liftOp ρ t F c (m + n) w) (l.mapDomain .inr) = 0 :=
    fun l => by
      rw [Finsupp.linearCombination_mapDomain]
      exact linComb_eq_zero (fun i => liftOp_inr_ne ρ t F i (by omega) w) l
  rcases x with a | i <;> rcases y with b | j
  · rw [extend_lin_inl_inl, Finsupp.linearCombination_mapDomain]
    refine Prod.ext (funext fun r => LinearMap.ext fun v => ?_) ?_
    · have h1 : (Finsupp.linearCombination R (fun c => liftOp ρ t F (.inl c) (m + n) w) (D.lin a b)).1 r v =
          Parity.koszulSign R (D.par a + D.par b) r •
            Finsupp.linearCombination R (fun c => t c (m + n) (w.1 r v)) (D.lin a b) := by
        refine (map_linComb (LinearMap.applyₗ (R := R) v ∘ₗ LinearMap.proj (R := R) r ∘ₗ LinearMap.fst R _ M)
          (fun c => liftOp ρ t F (.inl c) (m + n) w) (D.lin a b)).trans ?_
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
        refine Finsupp.sum_congr fun c hc => ?_
        rw [← D.lin_par a b c hc, smul_comm]
        rfl
      refine Eq.trans ?_ (congrArg (_ + ·) h1.symm)
      change Parity.koszulSign R (D.par a) r • t a m (Parity.koszulSign R (D.par b) r • t b n (w.1 r v)) =
        D.sg a b • Parity.koszulSign R (D.par b) r • t b n (Parity.koszulSign R (D.par a) r • t a m (w.1 r v)) + _
      rw [map_smul, map_smul, ht a b m n hm hn, Parity.koszulSign_add_left, smul_add, smul_add]
      module
    · have h1 : (Finsupp.linearCombination R (fun c => liftOp ρ t F (.inl c) (m + n) w) (D.lin a b)).2 =
          Finsupp.linearCombination R (fun c => t c (m + n) w.2) (D.lin a b) :=
        map_linComb (LinearMap.snd R _ M) (fun c => liftOp ρ t F (.inl c) (m + n) w) (D.lin a b)
      exact (ht a b m n hm hn w.2).trans (congrArg (_ + ·) h1.symm)
  · -- the operators of the first component commute with the evaluation at the vector `F j`
    rw [extend_lin_inl_inr, h0, add_zero]
    by_cases hj : n = -1
    · subst hj
      refine Prod.ext (funext fun r => ?_) ?_
      · change Parity.koszulSign R (D.par a) r • (t a m * 0) =
          Parity.koszulSign R (D.par a) (ρ.par j) • (0 : Module.End R M)
        rw [mul_zero, smul_zero, smul_zero]
      · change t a m (w.1 (ρ.par j) (F j)) = Parity.koszulSign R (D.par a) (ρ.par j) •
          Parity.koszulSign R (D.par a) (ρ.par j) • t a m (w.1 (ρ.par j) (F j))
        rw [smul_smul, Parity.koszulSign_mul_self, one_smul]
    · rw [liftOp_inr_ne ρ t F j hj, liftOp_inr_ne ρ t F j hj, map_zero, smul_zero]
  · rw [extend_lin_inr_inl, map_smul, h0, smul_zero, add_zero]
    by_cases hi : m = -1
    · subst hi
      refine Prod.ext (funext fun r => ?_) ?_
      · change (0 : Module.End R M) = Parity.koszulSign R (ρ.par i) (D.par b) •
          Parity.koszulSign R (D.par b) r • (t b n * 0)
        rw [mul_zero, smul_zero, smul_zero]
      · change Parity.koszulSign R (D.par b) (ρ.par i) • t b n (w.1 (ρ.par i) (F i)) =
          Parity.koszulSign R (ρ.par i) (D.par b) • t b n (w.1 (ρ.par i) (F i))
        rw [Parity.koszulSign_comm]
    · rw [liftOp_inr_ne ρ t F i hi, liftOp_inr_ne ρ t F i hi, map_zero, smul_zero]
  · -- the products of two letters are zero
    have h2 : ∀ i j m n, liftOp ρ t F (.inr i) m (liftOp ρ t F (.inr j) n w) = 0 := fun i j m n => by
      by_cases hj : n = -1
      · by_cases hi : m = -1
        · subst hi hj; rfl
        · rw [liftOp_inr_ne ρ t F i hi]
      · rw [liftOp_inr_ne ρ t F j hj, map_zero]
    rw [extend_lin_inr_inr, map_zero, h2, h2, smul_zero, add_zero]

end Relations

/-! ### The universal property -/

variable [Algebra ℚ R]

/-- **Linear maps on the Weyl module.** Let `D` satisfy the Jacobi identity, and let `ρ` be a representation with the
basis `m_j`. Let `t a m`, `m < 0`, be operators on a space `M` with the commutation relations of the creation modes
`a₍ₘ₎`, and let `F j` be arbitrary vectors of `M`. Then there is a linear map `L` on the algebra with letters with
`L(m_j) = F j` and `L(a₍ₘ₎v) = t a m (L v)` for `m < 0`. -/
theorem exists_weylLift_creation (h : IsLie D) (ρ : LetterRep D J) {t : G → ℤ → Module.End R M}
    (ht : ∀ a b m n, m < 0 → n < 0 → ∀ v, t a m (t b n v) = D.sg a b • t b n (t a m v) +
      Finsupp.linearCombination R (fun c => t c (m + n) v) (D.lin a b)) (F : J → M) :
    ∃ L : (D.extend ρ).Voa →ₗ[R] M, (∀ j, L (letterVec ρ j) = F j) ∧
      ∀ a m v, m < 0 → L (Voa.op (D.extend ρ) (.inl a) m v) = t a m (L v) := by
  obtain ⟨Λ, h0, h1⟩ := exists_bracketLift (h.extend ρ) (liftOp ρ t F) (fun x y m n hm hn w =>
    liftOp_comm ρ F ht x y m n hm hn w) (fun _ => 1, 0)
  refine ⟨LinearMap.snd R _ M ∘ₗ Λ, fun j => ?_, fun a m v hm => ?_⟩
  · refine (congrArg Prod.snd (h1 (.inr j) (-1) (Voa.vac _) (by omega))).trans ?_
    rw [h0]; rfl
  · exact congrArg Prod.snd (h1 (.inl a) m v hm)

/-- **The universal property of the Weyl module.** Let `D` satisfy the Jacobi identity, and let `S` be a module over
`Voa D` on the space `M`. Let `F j` be vectors of `M` on which the zero modes of the generators act by the
representation `ρ`, and which are annihilated by the positive modes. Then there is a linear map `L` on the algebra with
letters with `L(m_j) = F j` that commutes on the Weyl module of `ρ` with the modes of all elements of `Voa D`. -/
theorem exists_weylLift (h : IsLie D) (ρ : LetterRep D J) (S : VertexSuperModule R D.Voa M) (F : J → M)
    (h0 : ∀ a j, S.act 0 (Voa.gen D a) (F j) = Finsupp.linearCombination R F (ρ.act a j))
    (h1 : ∀ a j (n : ℕ), S.act ((n : ℤ) + 1) (Voa.gen D a) (F j) = 0) :
    ∃ L : (D.extend ρ).Voa →ₗ[R] M, (∀ j, L (letterVec ρ j) = F j) ∧
      ∀ (u : D.Voa) (n : ℤ), ∀ v ∈ weyl ρ, L (prod (𝕜 := R) n (extendHom ρ u) v) = S.act n u (L v) := by
  obtain ⟨L, h2, h3⟩ := exists_weylLift_creation h ρ (t := fun a m => S.act m (Voa.gen D a))
    (fun a b m n hm hn v => by
      rw [S.comm_gen, D.const_eq_zero_of_neg a b hm hn, zero_smul, add_zero]; rfl) F
  -- all modes of the generators, by induction over the words in creation operators
  have h4 : ∀ v ∈ weyl ρ, ∀ a n, L (Voa.op (D.extend ρ) (.inl a) n v) = S.act n (Voa.gen D a) (L v) := by
    let P : Submodule R (D.extend ρ).Voa :=
      { carrier := {v | ∀ a n, L (Voa.op (D.extend ρ) (.inl a) n v) = S.act n (Voa.gen D a) (L v)}
        add_mem' := fun hv hw a n => by rw [map_add, map_add, hv a n, hw a n, map_add, map_add]
        zero_mem' := fun a n => by rw [map_zero, map_zero, map_zero]
        smul_mem' := fun c v hv a n => by rw [map_smul, map_smul, hv a n, map_smul, map_smul] }
    refine weyl_le ρ (S := P) (fun j a n => ?_) fun b m v hm hv a n => ?_
    · rcases lt_trichotomy n 0 with hn | rfl | hn
      · exact h3 a n _ hn
      · rw [op_letterVec_zero, h2, h0, letterMap, map_linComb]
        exact congrArg (fun F => Finsupp.linearCombination R F _) (funext h2)
      · obtain ⟨n, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
        rw [op_letterVec_pos ρ a j (by omega), h2, h1, map_zero]
    · rw [Voa.op_op, map_add, map_add, map_smul, map_smul, h3 b m _ hm, h3 b m _ hm, hv a n, S.comm_gen a b n m,
        extend_lin_inl_inl, Finsupp.linearCombination_mapDomain, map_linComb]
      refine congrArg₂ (· + ·) (congrArg (D.sg a b • S.act m (Voa.gen D b) (S.act n (Voa.gen D a) (L v)) + ·) ?_) rfl
      exact congrArg (fun F => Finsupp.linearCombination R F (D.lin a b)) (funext fun c => hv c _)
  refine ⟨L, h2, fun u n v hv => ?_⟩
  exact VertexSuperModule.map_act_of_gen (S := VertexSuperModule.ofHom (extendHom ρ)) (N := weyl ρ)
    (fun a n v hv => prod_mem_weyl ρ _ n hv) (fun a n v hv => by
      rw [VertexSuperModule.ofHom_act, extendHom_gen, Voa.prod_gen]; exact h4 v hv a n) u n hv

end VertexAlgebraTools
