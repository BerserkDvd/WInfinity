module

public import W1Infinity.BRST.Bounds
public import W1Infinity.BRST.Hook.Reduction

import W1Infinity.BRST.Hook.HookBound
import VertexAlgebraTools.LeadingTerms.LinearComplexes

/-!
# The upper bound for the coset with `N = M + 1`

The coset `oneCoset p Ψ` is the commutant of the currents of `𝔤𝔩(M|L)` in the affine algebra `V^Ψ(𝔤𝔩(M+1|L))`. It is
the case `n = 1` of the coset of the Drinfeld–Sokolov reduction for a nilpotent element with one Jordan block of the
size `n` (`hookCoset`): for `n = 1` the nilpotent element is zero, `𝔭` is the whole Lie superalgebra `𝔤𝔩(M+1|L)`,
there are no ghosts, and all vectors are closed.

* `finrank_oneCoset_le`: for irrational `Ψ` the dimension of the space of the vectors of a given conformal weight in
  the coset is at most the dimension of the space of the vectors of this weight in `hookInv K p 1`. The elements of
  `hookInv K p 1` are the invariant vectors that are formed with a free field `c` of weight one, with free fields `y_a`
  and with the derivatives of the fields `x_a`.

*Proof.* The homomorphism `toNeg` from `V^Ψ(𝔤𝔩(M+1|L))` to the affine algebra of `𝔭` for `n = 1` renames the generators.
It is injective, it preserves the weights, and it maps the coset to the coset of the reduction. So the bound is a
special case of `finrank_hookCoset_le`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE Hook

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) (Ψ : K)

omit [Fintype I] [DecidableEq I] in
/-- For `n = 1` all matrix units have the degree zero. -/
private theorem deg_one (x : Row 1 I × Row 1 I) : deg (0 : Fin 1) x = 0 := by
  unfold deg; rw [Subsingleton.elim (col (0 : Fin 1) x.2) (col 0 x.1), sub_self]

/-- **For one column every vector of the affine algebra of `𝔭` is closed**, because there are no ghosts. -/
theorem mem_hookClosed_of_one (v : NegAlgebra p (0 : Fin 1) Ψ) : v ∈ (hookClosed p 0 Ψ).carrier := by
  have : IsEmpty (Pos I (0 : Fin 1)) := ⟨fun x => absurd (deg_one x.1) x.2.ne'⟩
  rw [mem_hookClosed, MatterCurrents.Q, MatterCurrents.q, Finset.univ_eq_empty, Finset.sum_empty,
    smul_zero, map_zero, LinearMap.zero_apply]

/-- The row that belongs to an index of `𝔤𝔩(M+1|L)`. -/
private def row (o : Option I) : Row 1 I := o.elim (.inl 0) .inr

/-- The homomorphism from the affine algebra of `𝔤𝔩(M+1|L)` to the affine algebra of `𝔭` for `n = 1`. -/
private def toNeg : VertexAlgHom K (VGl (oneParity p) Ψ) (NegAlgebra p (0 : Fin 1) Ψ) :=
  (blockCurr_hasOPE p (0 : Fin 1) Ψ).lift

/-- `toNeg` maps generators to generators. -/
private theorem toNeg_gen (x : Option I × Option I) :
    toNeg p Ψ (Voa.gen _ x) = Voa.gen _ ⟨(row x.1, row x.2), (deg_one _).le⟩ :=
  (HasOPE.lift_gen _ x).trans (neg_eq_gen p 0 Ψ (z := (row x.1, row x.2)) (deg_one _).le)

/-- `toNeg` is injective, because it maps different generators to different generators. -/
private theorem toNeg_injective : Function.Injective (toNeg p Ψ) := by
  have hrow : Function.Injective (row (I := I)) := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h (by simp [row])
    · exact absurd h (by simp [row])
    · exact congrArg some (Sum.inr_injective h)
  refine (hom_injective_of_symbol (ρ := fun _ => 1) (negOPE_isLie p 0 Ψ) (glOPE_isLie _ _ _)
    ⟨fun _ _ _ _ => Nat.lt_succ_self 1, fun _ _ _ => Nat.zero_lt_two⟩
    (j := fun x : Option I × Option I => (⟨(row x.1, row x.2), (deg_one _).le⟩ : Neg I (0 : Fin 1)))
    (fun x y h => ?_) ⟨fun _ _ _ _ => Nat.lt_succ_self 1, fun _ _ _ => Nat.zero_lt_two⟩ (fun x => ?_) fun x => by
      rw [toNeg_gen, sub_self]; exact zero_mem _).1
  · have h1 := congrArg Subtype.val h
    exact Prod.ext (hrow (congrArg Prod.fst h1)) (hrow (congrArg Prod.snd h1))
  · obtain ⟨_ | a, _ | b⟩ := x <;> rfl

/-- `toNeg` preserves the conformal weights. -/
private theorem energy_toNeg (v : VGl (oneParity p) Ψ) : (hookWeight p (0 : Fin 1) Ψ).energy (toNeg p Ψ v) =
    toNeg p Ψ ((glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).energy v) := by
  have hop : ∀ x m v, toNeg p Ψ (Voa.op _ x m v) = Voa.op _ ⟨(row x.1, row x.2), (deg_one _).le⟩ m (toNeg p Ψ v) :=
    fun x m v => by rw [← Voa.prod_gen, VertexAlgHom.map_prod, toNeg_gen, Voa.prod_gen]
  set w := glWeight (oneParity p) (Ψ - sdim K (oneParity p)) (1 : K)
  refine Voa.linearMap_ext (f := (hookWeight p (0 : Fin 1) Ψ).energy ∘ₗ (toNeg p Ψ).toLinearMap)
    (g := (toNeg p Ψ).toLinearMap ∘ₗ w.energy) ?_ (fun x m v _ hv => ?_) v
  · change (hookWeight p (0 : Fin 1) Ψ).energy (toNeg p Ψ (vac (𝕜 := K))) = toNeg p Ψ (w.energy (Voa.vac _))
    rw [w.energy_vac, map_zero, VertexAlgHom.map_vac]
    exact Weight.energy_vac _
  · change (hookWeight p (0 : Fin 1) Ψ).energy (toNeg p Ψ v) = toNeg p Ψ (w.energy v) at hv
    change (hookWeight p (0 : Fin 1) Ψ).energy (toNeg p Ψ _) = toNeg p Ψ (w.energy _)
    rw [hop, Weight.energy_op, Weight.energy_op, map_add, map_smul, hop, hop, hv]
    congr 3
    have h : (hookWeight p (0 : Fin 1) Ψ).wt ⟨(row x.1, row x.2), (deg_one _).le⟩ = 2 := by
      change 2 * (1 + ((col (0 : Fin 1) _ : ℕ) - (col (0 : Fin 1) _ : ℕ))) = 2
      omega
    unfold Weight.deg
    rw [h]
    rfl

/-- **The upper bound for the coset with `N = M + 1`.** For irrational `Ψ` the dimension of the space of the vectors of
the weight `w/2` in the coset of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))` is at most the dimension of the space of the invariant
vectors of this weight that are formed with the free fields `c`, `y_a` and with the derivatives of `x_a`. -/
theorem finrank_oneCoset_le {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (w : ℕ) :
    Module.finrank K ↥((oneCoset p Ψ).carrier ⊓ (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).wtSpace w) ≤
      Module.finrank K ↥(hookInv K p 1 ⊓ (hookFreeWeight K p 1).wtSpace w) := by
  have : CharZero K := algebraRat.charZero K
  have hf : ∀ v ∈ (oneCoset p Ψ).carrier ⊓ (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).wtSpace w,
      (toNeg p Ψ).toLinearMap v ∈
        (hookCoset p (0 : Fin 1) Ψ).carrier ⊓ (hookWeight p (0 : Fin 1) Ψ).wtSpace w := fun v hv => by
    refine ⟨⟨mem_hookClosed_of_one p Ψ _, mem_commutant.mpr fun x m => ?_⟩, (Weight.mem_wtSpace _).mpr ?_⟩
    · have h : innerCurr p (0 : Fin 1) Ψ x =
          toNeg p Ψ (curr (oneParity p) (Ψ - sdim K (oneParity p)) 1 (some x.1, some x.2)) :=
        (HasOPE.lift_gen (blockCurr_hasOPE p (0 : Fin 1) Ψ) (some x.1, some x.2)).symm
      change prod (𝕜 := K) (m : ℤ) (innerCurr p (0 : Fin 1) Ψ x) (toNeg p Ψ v) = 0
      rw [h, ← VertexAlgHom.map_prod]
      exact (congrArg _ (mem_commutant.mp hv.1 x m)).trans (map_zero _)
    · exact (energy_toNeg p Ψ v).trans ((congrArg _ ((Weight.mem_wtSpace _).mp hv.2)).trans (map_smul _ _ _))
  have hfin := (hookWeight p (0 : Fin 1) Ψ).finite_wtSpace
    (fun x => Nat.mul_pos two_pos (Nat.add_pos_left one_pos _)) two_pos w
  have : Module.Finite K ↥((hookCoset p (0 : Fin 1) Ψ).carrier ⊓ (hookWeight p (0 : Fin 1) Ψ).wtSpace w) :=
    Submodule.finiteDimensional_of_le inf_le_right
  refine (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.restrict _ hf) fun u v h => Subtype.ext ?_).trans
    (finrank_hookCoset_le p (0 : Fin 1) hΨ w)
  exact toNeg_injective p Ψ (congrArg Subtype.val h)

end W1Infinity.BRST
