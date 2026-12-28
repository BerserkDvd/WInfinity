module

public import W1Infinity.VertexAlgebra.Submodule

/-!
# Families of vectors of a module

Let `M` be a module over an even vertex algebra `V` and let `J` be a finite set. Then the space `J → M` of the families
of vectors of `M` is a module over `V`, with the action on every component (`VertexModule.pi`). It is the direct sum of
copies of `M`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.VertexModule

open W1Infinity.VOA VertexSuperAlgebra SubmoduleAux
open W1Infinity.Algebra hiding invFact

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup M] [Module R M] [VertexModule R V M]

/-- A finite sum of families, where the components of the summands vanish for large indices, is computed in every
component. -/
theorem finiteSum_pi {J : Type*} [Finite J] {F : J → ℕ → M} (hF : ∀ i, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → F i j = 0) :
    finiteSum (fun j i => F i j) = fun i => finiteSum (F i) := by
  choose N hN using hF
  have := Fintype.ofFinite J
  have h : ∃ K : ℕ, ∀ j : ℕ, K ≤ j → (fun i => F i j) = 0 := ⟨∑ i, N i, fun j hj => funext fun i =>
    hN i j ((Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hj)⟩
  exact funext fun i => map_finiteSum_add (Pi.evalAddMonoidHom (fun _ => M) i) h

variable (R V M) in
/-- **The module of the families of vectors of a module**, indexed by a finite set. -/
@[reducible] def pi (J : Type*) [Finite J] : VertexModule R V (J → M) where
  act n :=
    { toFun := fun a => LinearMap.pi fun i => (act (R := R) n a).comp (LinearMap.proj i)
      map_add' := fun a b => by ext x i; simp
      map_smul' := fun c a => by ext x i; simp }
  truncation a x := by
    choose N hN using fun i => truncation (R := R) a (x i)
    have := Fintype.ofFinite J
    refine ⟨∑ i, N i, fun n hn => funext fun i => hN i n (le_trans ?_ hn)⟩
    exact_mod_cast Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  vac_neg_one x := funext fun i => vac_neg_one (x i)
  vac_ne n x hn := funext fun i => vac_ne n (x i) hn
  borcherds a b x m n k := (finiteSum_pi fun i => borcherds_left_support a b (x i) m n k).trans
    ((funext fun i => borcherds a b (x i) m n k).trans
      (finiteSum_pi fun i => borcherds_right_support a b (x i) m n k).symm)

/-- The modes act on every component of a family. -/
@[simp] theorem pi_act (J : Type*) [Finite J] (n : ℤ) (a : V) (x : J → M) (i : J) :
    (pi R V M J).act n a x i = act (R := R) n a (x i) := rfl

end W1Infinity.VertexModule
