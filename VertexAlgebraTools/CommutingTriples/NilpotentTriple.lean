module

public import VertexAlgebraTools.CommutingTriples.TripleCurl

/-!
# Commuting nilpotent triples

The transpose of a commuting nilpotent triple is such a triple on the dual space (`Rep.dual`). With any identification
of a finite space with its dual, transposition permutes the triples on this space (`Rep.mirror`). Conjugation does not
change the dimension of the space of solutions of `curl X u = 0` (`Rep.move_curl`), and transposition does not change
it either (`curl_dual` in `TripleCurl`). The solutions are the columns that extend the triple by a trivial
one-dimensional space; the changes of the splitting are not divided out, so this is not the dimension of `Ext¹`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A commuting nilpotent triple on a fixed vector space. -/
@[ext] structure Rep (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  act : Fin 3 → Module.End K V
  comm : ∀ i j v, act i (act j v) = act j (act i v)
  nil : ∀ i, IsNilpotent (act i)

/-- There are finitely many linear maps between finite spaces. This is a case of `DFunLike.finite`, which is not an
instance in Mathlib; the files on triples use it as a local instance. -/
theorem finite_linear {W : Type*} [AddCommGroup W] [Module K W] [Finite V] [Finite W] :
    Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (⇑f : V → W)) DFunLike.coe_injective

attribute [local instance] finite_linear

instance [Finite V] : Finite (Rep K V) :=
  Finite.of_injective Rep.act (fun _ _ h => Rep.ext h)

/-- Passing to the dual commutes with powers. -/
theorem dual_pow (A : Module.End K V) (n : ℕ) : (A.dualMap)^n = (A^n).dualMap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, pow_succ' A]
    rfl

variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- Linear maps intertwining three operators. -/
def Maps (X : Fin 3 → Module.End K V) (Y : Fin 3 → Module.End K W) :=
  {f : V →ₗ[K] W // ∀ i v, f (X i v) = Y i (f v)}

instance (X : Fin 3 → Module.End K V) (Y : Fin 3 → Module.End K W) [Finite V] [Finite W] :
    Finite (Maps X Y) := by unfold Maps; infer_instance

/-- Change of coordinates on the source of an intertwiner. -/
def mapsEquiv {X : Fin 3 → Module.End K V} {Z : Fin 3 → Module.End K U}
    (e : V ≃ₗ[K] U) (h : ∀ i v, e (X i v) = Z i (e v)) (Y : Fin 3 → Module.End K W) :
    Maps Z Y ≃ Maps X Y where
  toFun f := ⟨f.val.comp e.toLinearMap, fun i v => by simp only [comp_apply, LinearEquiv.coe_coe, h, f.property]⟩
  invFun g := ⟨g.val.comp e.symm.toLinearMap, fun i v => by
    obtain ⟨v, rfl⟩ := e.surjective v
    simp only [comp_apply, LinearEquiv.coe_coe, ← h, e.symm_apply_apply, g.property]⟩
  left_inv f := by apply Subtype.ext; ext; simp
  right_inv g := by apply Subtype.ext; ext; simp

namespace Rep

variable (D : Rep K V)

/-- Transpose all three operators. -/
def dual : Rep K (Dual K V) where
  act := transpose D.act
  comm i j u := by
    apply LinearMap.ext
    intro v
    exact congrArg u (D.comm j i v)
  nil i := by
    obtain ⟨n, hn⟩ := D.nil i
    refine ⟨n, ?_⟩
    rw [transpose, dual_pow, hn]
    ext
    simp

/-- Conjugate the operators by an arbitrary linear equivalence. -/
def move (e : V ≃ₗ[K] U) : Rep K U where
  act i := LinearEquiv.conjAlgEquiv K e (D.act i)
  comm i j v := by
    change e (D.act i (e.symm (e (D.act j (e.symm v))))) = e (D.act j (e.symm (e (D.act i (e.symm v)))))
    rw [e.symm_apply_apply, e.symm_apply_apply, D.comm]
  nil i := by
    obtain ⟨n, hn⟩ := D.nil i
    exact ⟨n, by rw [← map_pow, hn, map_zero]⟩

/-- Conjugation intertwines the operators. -/
theorem move_act (e : V ≃ₗ[K] U) (i) (x : V) : (D.move e).act i (e x) = e (D.act i x) := by
  change e (D.act i (e.symm (e x))) = _
  rw [e.symm_apply_apply]

/-- Conjugating the operators transports the kernel of the compatibility equations. -/
theorem move_curl (e : V ≃ₗ[K] U) :
    finrank K (ker (curl (D.move e).act)) = finrank K (ker (curl D.act)) := by
  symm
  apply kernel_dimension _ _ (LinearEquiv.piCongrRight fun _ => e)
  intro v
  rw [curl_eq_zero, curl_eq_zero]
  change _ ↔ ∀ i j, (D.move e).act i (e (v j)) = (D.move e).act j (e (v i))
  simp only [move_act, e.injective.eq_iff]

/-- If `V` is a finite set, for example a finite-dimensional space over a finite field, the transposition in any chosen
coordinates permutes the triples on `V`. -/
def mirror [Finite V] (e : Dual K V ≃ₗ[K] V) : Equiv.Perm (Rep K V) := by
  apply Equiv.ofBijective (fun X : Rep K V => X.dual.move e)
  apply Finite.injective_iff_bijective.mp
  intro X Y h
  apply Rep.ext
  funext i
  have ht : (X.act i).dualMap = (Y.act i).dualMap :=
    (LinearEquiv.conjAlgEquiv K e).injective (congrArg (fun D : Rep K V => D.act i) h)
  apply LinearMap.ext
  intro v
  apply Module.eval_apply_injective K
  exact LinearMap.ext fun f => LinearMap.congr_fun (LinearMap.congr_fun ht f) v

end Rep

end VertexAlgebraTools.Triples
