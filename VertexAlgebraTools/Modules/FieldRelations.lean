module

public import VertexAlgebraTools.Modules.LocalFields

/-!
# Checking relations on generating fields

Pair the generators with fields and compute the same products on
both sides. The only test is that a zero state always gives the
zero field. The iterate criterion then gives a vertex module.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {R V M ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V] [AddCommGroup M] [Module R M]
  (g : ι → V) (A : ι → VField R M)

/-- Evaluate the same expression in states and fields. -/
inductive FieldPair : V → VField R M → Prop
  | vacuum : FieldPair (vac (𝕜 := R)) VField.idField
  | gen (i : ι) : FieldPair (g i) (A i)
  | add {x y X Y} : FieldPair x X → FieldPair y Y → FieldPair (x + y) (X + Y)
  | smul (r : R) {x X} : FieldPair x X → FieldPair (r • x) (r • X)
  | mul (n : ℤ) {x y X Y} : FieldPair x X → FieldPair y Y →
      FieldPair (prod (𝕜 := R) n x y) (fieldProd n X Y)

/-- Every identity of states holds for the corresponding products of fields. -/
def FieldRelations : Prop := ∀ X, FieldPair g A 0 X → X = 0

variable {g A}

/-- Subtraction turns the zero criterion into uniqueness for every state. -/
theorem FieldRelations.unique (h : FieldRelations g A) {x X Y}
    (hx : FieldPair g A x X) (hy : FieldPair g A x Y) : X = Y := by
  have e := hx.add (hy.smul (-1 : R))
  rw [neg_one_smul, add_neg_cancel, neg_one_smul, ← sub_eq_add_neg] at e
  exact sub_eq_zero.mp (h _ e)

private theorem all_pairs
    (hg : ∀ D : Submodule R V, vac (𝕜 := R) ∈ D →
      (∀ n : ℤ, ∀ x ∈ D, ∀ y ∈ D, prod (𝕜 := R) n x y ∈ D) → (∀ i, g i ∈ D) → D = ⊤)
    (x : V) : ∃ X, FieldPair g A x X := by
  let D : Submodule R V := {
    carrier := {y | ∃ Y, FieldPair g A y Y}
    zero_mem' := by
      have h := FieldPair.smul (g := g) (A := A) (0 : R) .vacuum
      rw [zero_smul] at h
      exact ⟨_, h⟩
    add_mem' := by
      rintro _ _ ⟨_, h⟩ ⟨_, k⟩
      exact ⟨_, h.add k⟩
    smul_mem' := by
      rintro r _ ⟨_, h⟩
      exact ⟨_, h.smul r⟩ }
  have ht : D = ⊤ := by
    refine hg D ⟨_, .vacuum⟩ ?_ (fun i => ⟨_, .gen i⟩)
    rintro n _ ⟨_, h⟩ _ ⟨_, k⟩
    exact ⟨_, h.mul n k⟩
  exact show x ∈ D by rw [ht]; exact Submodule.mem_top

/-- If every expression in the generators that is zero in `V` is zero for the fields as well (`FieldRelations`), the
fields define a module structure on `M`. No grading of `M` is needed. -/
theorem FieldRelations.realize (h : FieldRelations g A)
    (hg : ∀ D : Submodule R V, vac (𝕜 := R) ∈ D →
      (∀ n : ℤ, ∀ x ∈ D, ∀ y ∈ D, prod (𝕜 := R) n x y ∈ D) → (∀ i, g i ∈ D) → D = ⊤) :
    ∃ _ : VertexModule R V M, ∀ i, moduleField (R := R) M (g i) = A i := by
  choose Y hy using all_pairs (A := A) hg
  let F : V →ₗ[R] VField R M := {
    toFun := Y
    map_add' := fun x y => h.unique (hy _) ((hy x).add (hy y))
    map_smul' := fun r x => h.unique (hy _) ((hy x).smul r) }
  let D := moduleOfFields F (h.unique (hy _) .vacuum)
    (fun n x y => h.unique (hy _) ((hy x).mul n (hy y)))
  exact ⟨D, fun i => h.unique (hy (g i)) (.gen i)⟩

/-- In a module, the iterate identity evaluates every pair. -/
theorem FieldPair.evaluate [VertexModule R V M] (ha : ∀ i, moduleField (R := R) M (g i) = A i)
    {x X} (h : FieldPair g A x X) : moduleField (R := R) M x = X := by
  induction h with
  | vacuum => exact moduleField_vac
  | gen i => exact ha i
  | add _ _ ih jh =>
    rw [← ih, ← jh]
    ext n v
    exact LinearMap.congr_fun (map_add (VertexModule.act (R := R) (M := M) n) _ _) v
  | smul r _ ih =>
    rw [← ih]
    ext n v
    exact LinearMap.congr_fun (map_smul (VertexModule.act (R := R) (M := M) n) r _) v
  | mul n _ _ ih jh => rw [moduleField_prod, ih, jh]

/-- The relations hold for the fields of any module. -/
theorem fieldRelations_of_module [VertexModule R V M]
    (ha : ∀ i, moduleField (R := R) M (g i) = A i) : FieldRelations g A := by
  intro X h
  rw [← h.evaluate ha]
  ext n v
  rw [moduleField_mode, map_zero]
  rfl

end VertexAlgebraTools
