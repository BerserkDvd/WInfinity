module

public import VertexAlgebraTools.Basic.Definition
public import VertexAlgebraTools.IndexCalculus.Signs

/-!
# The calculus for operator products: realizations and values of terms

A realization (`Realization`) of a signature consists of an index set with sorts and parities and of fields in a
vertex superalgebra, whose operator products are the ones listed in the signature. Then every word of operators has a
value for given values of its labels (`Realization.wv`), and a term has the value `Realization.tv`: the sum over the
bound labels of coefficient, sign, deltas and word, applied to the vacuum. The values `ρ` of the free labels are
fixed.

The main statement of this file is `Realization.swapT_sound`: the exchange of two neighbouring operators, together with
the terms from their commutator, does not change the value. The commutator formula follows from the Borcherds identity
(`Realization.comm`).
-/

@[expose] public section

namespace VertexAlgebraTools.IndexCalculus

open VertexSuperAlgebra

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀]

/-- The parity as a truth value: `true` means odd. -/
def toPar (b : Bool) : Parity := if b then .odd else .even

omit [Algebra ℚ K] in
/-- The Koszul sign in terms of truth values. -/
theorem koszul_toPar (a b : Bool) : Parity.koszulSign K (toPar a) (toPar b) = if a && b then -1 else 1 := by
  cases a <;> cases b <;> simp [toPar]

/-- The sum of two parities. -/
theorem toPar_xor (a b : Bool) : toPar (xor a b) = toPar a + toPar b := by cases a <;> cases b <;> rfl

/-- The value `a` is possible for an index of the sort `s`. -/
def GoodIx (so : 𝕀 → ℕ) (s : ℕ) (a : Ix 𝕀) : Prop := if s = 0 then a = .none else ∃ i, a = .idx i ∧ so i = s

/-- The values of the labels `0, …, 5` in a term of an operator product. -/
def args (a b c d : Ix 𝕀) : ℕ → Ix 𝕀
  | 0 => .none
  | 1 => .unit
  | 2 => a
  | 3 => b
  | 4 => c
  | _ => d

/-- A realization of the signature `S`: fields `g t a b` of all types `t` with indices `a`, `b` in a vertex
superalgebra `M`, with the parities and the operator products of `S`. `val` are the values of the variables. -/
structure Realization (S : Sig) (K M 𝕀 : Type*) [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
    [VertexSuperAlgebra K M] [Fintype 𝕀] [DecidableEq 𝕀] where
  /-- the sort of an index -/
  so : 𝕀 → ℕ
  /-- the parity of an index (`true` means odd) -/
  pa : 𝕀 → Bool
  /-- the values of the variables of the polynomials -/
  val : ℕ → K
  /-- the field of the type `t` with the indices `a`, `b` -/
  g : ℕ → Ix 𝕀 → Ix 𝕀 → M
  /-- the parity of the field is the sum of its intrinsic parity and the parities of its indices -/
  parity : ∀ t a b, GoodIx so (S.ls t) a → GoodIx so (S.rs t) b →
    proj (𝕜 := K) (toPar (xor (S.od t) (xor (a.par pa) (b.par pa)))) (g t a b) = g t a b
  /-- the products `a₍₀₎b` of the fields -/
  ope0 : ∀ t u a b c d, GoodIx so (S.ls t) a → GoodIx so (S.rs t) b → GoodIx so (S.ls u) c → GoodIx so (S.rs u) d →
    prod (𝕜 := K) 0 (g t a b) (g u c d) = ((S.ope0 t u).map fun r =>
      (ev val r.cf * signValue pa K (args a b c d) r.sg * dlt K (args a b c d) r.dl) • (match r.op with
        | none => vac (𝕜 := K)
        | some (v, x, y) => g v (args a b c d x) (args a b c d y))).sum
  /-- the products `a₍₁₎b` of the fields -/
  ope1 : ∀ t u a b c d, GoodIx so (S.ls t) a → GoodIx so (S.rs t) b → GoodIx so (S.ls u) c → GoodIx so (S.rs u) d →
    prod (𝕜 := K) 1 (g t a b) (g u c d) = ((S.ope1 t u).map fun r =>
      (ev val r.cf * signValue pa K (args a b c d) r.sg * dlt K (args a b c d) r.dl) • (match r.op with
        | none => vac (𝕜 := K)
        | some (v, x, y) => g v (args a b c d x) (args a b c d y))).sum
  /-- the products `a₍ₙ₎b` with `n ≥ 2` vanish -/
  ope_ge : ∀ t u a b c d (n : ℤ), 2 ≤ n → GoodIx so (S.ls t) a → GoodIx so (S.rs t) b → GoodIx so (S.ls u) c →
    GoodIx so (S.rs u) d → prod (𝕜 := K) n (g t a b) (g u c d) = 0
  /-- the value of the polynomial `dv s` is the superdimension of the sort `s` -/
  dims : ∀ s, ev val (S.dv s) = ∑ i with so i = s, if pa i then (-1 : K) else 1

variable {S : Sig} (R : Realization S K M 𝕀)

namespace Realization

/-- The operator that belongs to a letter, for given values of the labels. -/
def opv (φ : ℕ → Ix 𝕀) (o : Op) : M →ₗ[K] M := prod (𝕜 := K) o.md (R.g o.ty (φ o.l) (φ o.r))

/-- The word `ops` applied to the vector `v`. -/
def wv (φ : ℕ → Ix 𝕀) (ops : List Op) (v : M) : M := ops.foldr (fun o v => R.opv φ o v) v

/-- The empty word is the identity. -/
@[simp] theorem wv_nil (φ : ℕ → Ix 𝕀) (v : M) : R.wv φ [] v = v := rfl

/-- The first letter of a word acts last. -/
@[simp] theorem wv_cons (φ : ℕ → Ix 𝕀) (o : Op) (ops : List Op) (v : M) :
    R.wv φ (o :: ops) v = R.opv φ o (R.wv φ ops v) := rfl

/-- The word `A B` acts as `B` followed by `A`. -/
theorem wv_append (φ : ℕ → Ix 𝕀) (A B : List Op) (v : M) : R.wv φ (A ++ B) v = R.wv φ A (R.wv φ B v) := by
  simp [wv]

/-- Words are additive. -/
private theorem wv_add (φ : ℕ → Ix 𝕀) (A : List Op) (v w : M) : R.wv φ A (v + w) = R.wv φ A v + R.wv φ A w := by
  induction A with
  | nil => rfl
  | cons o A ih => simp [ih]

/-- Words commute with scalars. -/
private theorem wv_smul (φ : ℕ → Ix 𝕀) (A : List Op) (c : K) (v : M) : R.wv φ A (c • v) = c • R.wv φ A v := by
  induction A with
  | nil => rfl
  | cons o A ih => simp [ih]

/-- Words map zero to zero. -/
private theorem wv_zero (φ : ℕ → Ix 𝕀) (A : List Op) : R.wv φ A 0 = 0 := by
  induction A with
  | nil => rfl
  | cons o A ih => simp [ih]

/-- Words commute with sums. -/
private theorem wv_sum (φ : ℕ → Ix 𝕀) (A : List Op) {α : Type*} (L : List α) (f : α → M) :
    R.wv φ A (L.map f).sum = (L.map fun x => R.wv φ A (f x)).sum := by
  induction L with
  | nil => simp [wv_zero]
  | cons x L ih => simp [wv_add, ih]

/-- The effect of a substitution of labels on a word. -/
theorem wv_subO (φ : ℕ → Ix 𝕀) (f : ℕ → ℕ) (A : List Op) (v : M) : R.wv φ (subO f A) v = R.wv (φ ∘ f) A v := by
  induction A with
  | nil => rfl
  | cons o A ih =>
    have : subO f (o :: A) = ⟨o.ty, o.md, f o.l, f o.r⟩ :: subO f A := rfl
    rw [this, wv_cons, ih, wv_cons]; rfl

/-- The labels of the letter `o` have possible values. -/
def Good (φ : ℕ → Ix 𝕀) (o : Op) : Prop := GoodIx R.so (S.ls o.ty) (φ o.l) ∧ GoodIx R.so (S.rs o.ty) (φ o.r)

omit [Fintype 𝕀] [DecidableEq 𝕀] in
/-- The labels `2, …, 5` are the indices of the two operators. -/
theorem args_comp {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) (o1 o2 : Op) :
    φ ∘ argl o1 o2 = args (φ o1.l) (φ o1.r) (φ o2.l) (φ o2.r) := by
  funext n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | _ + 5 => rfl

omit [Fintype 𝕀] [DecidableEq 𝕀] in
/-- The labels in `parl` add up to the parity of the field. -/
theorem parOf_parl {pa : 𝕀 → Bool} {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) (o : Op) :
    parOf (pa := pa) φ (parl S o) = xor (S.od o.ty) (xor ((φ o.l).par pa) ((φ o.r).par pa)) := by
  unfold parl
  cases S.od o.ty <;> by_cases h2 : o.l = 0 <;> by_cases h3 : o.r = 0 <;> simp [parOf, h0, h1, h2, h3, Ix.par]

/-- The value of a term of the commutator, applied to a vector. -/
def cv (φ : ℕ → Ix 𝕀) (o1 o2 : Op) (x : ℤ × RTerm × ℤ) (v : M) : M :=
  ((x.1 : K) * (ev R.val x.2.1.cf * signValue R.pa K (φ ∘ argl o1 o2) x.2.1.sg * dlt K (φ ∘ argl o1 o2) x.2.1.dl)) •
    (match x.2.1.op with
      | none => if x.2.2 = -1 then v else 0
      | some (ty, a, b) => R.opv (φ ∘ argl o1 o2) ⟨ty, x.2.2, a, b⟩ v)

private theorem prod_rsum (φ : ℕ → Ix 𝕀) (m c : ℤ) (o1 o2 : Op) (L : List RTerm) (v : M) :
    (c : K) • prod (𝕜 := K) m ((L.map fun r => (ev R.val r.cf * signValue R.pa K (φ ∘ argl o1 o2) r.sg *
        dlt K (φ ∘ argl o1 o2) r.dl) •
      (match r.op with
        | none => vac (𝕜 := K)
        | some (v, x, y) => R.g v ((φ ∘ argl o1 o2) x) ((φ ∘ argl o1 o2) y))).sum) v =
      ((L.map fun r => (c, r, m)).map fun x => R.cv φ o1 o2 x v).sum := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, smul_add]
    rw [ih]
    congr 1
    rw [map_smul, LinearMap.smul_apply, smul_smul]
    unfold cv
    congr 1
    rcases h : r.op with _ | ⟨ty, a, b⟩
    · simp only
      split_ifs with hm
      · rw [hm, vac_neg_one]
      · exact vac_prod_ne _ _ hm
    · rfl

/-- **The commutator** of two operators. -/
theorem comm {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) {o1 o2 : Op} (g1 : R.Good φ o1)
    (g2 : R.Good φ o2) (v : M) :
    R.opv φ o1 (R.opv φ o2 v) = signValue R.pa K φ (sgMul (parl S o1) (parl S o2)) • R.opv φ o2 (R.opv φ o1 v) +
      ((comm1 S o1 o2).map fun x => R.cv φ o1 o2 x v).sum := by
  have h := borcherds_comm (𝕜 := K) v o1.md o2.md (R.parity o1.ty _ _ g1.1 g1.2) (R.parity o2.ty _ _ g2.1 g2.2)
  rw [koszul_toPar, sub_eq_iff_eq_add'] at h
  rw [sgn_sgMul, parOf_parl h0 h1, parOf_parl h0 h1]
  refine h.trans ?_
  congr 1
  rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [R.ope_ge _ _ _ _ _ _ _ (by exact_mod_cast hj) g1.1 g1.2 g2.1 g2.2]; simp]
  rw [Finset.sum_range_succ, Finset.sum_range_one, genChoose_zero_right, one_smul, genChoose_one_right, Nat.cast_zero,
      Nat.cast_one, sub_zero,
    R.ope0 _ _ _ _ _ _ g1.1 g1.2 g2.1 g2.2, R.ope1 _ _ _ _ _ _ g1.1 g1.2 g2.1 g2.2, ← args_comp h0 h1]
  unfold comm1
  rw [List.map_append, List.sum_append]
  have e0 := R.prod_rsum φ (o1.md + o2.md) 1 o1 o2 (S.ope0 o1.ty o2.ty) v
  rw [Int.cast_one, one_smul] at e0
  have e1 := R.prod_rsum φ (o1.md + o2.md - 1) o1.md o1 o2 (S.ope1 o1.ty o2.ty) v
  rw [e0, e1]
  congr 1
  split_ifs with hm
  · rw [← e1, hm]; simp
  · rfl

/-! ### Values of terms -/

/-- The value of a term for given values of all labels. -/
def tv0 (φ : ℕ → Ix 𝕀) (t : Term) : M :=
  (ev R.val t.cf * signValue R.pa K φ t.sg * dlt K φ t.dl) • R.wv φ t.ops (vac (𝕜 := K))

/-- **The commutator step** does not change the value: two neighbouring operators are exchanged and the terms from the
commutator are added. -/
theorem swapT_sound {φ : ℕ → Ix 𝕀} (h0 : φ 0 = .none) (h1 : φ 1 = .unit) {t : Term} {pre post : List Op} {o1 o2 : Op}
    (ht : t.ops = pre ++ o1 :: o2 :: post) (g1 : R.Good φ o1) (g2 : R.Good φ o2) :
    R.tv0 φ t = ((swapT S t pre o1 o2 post).map (R.tv0 φ)).sum := by
  unfold tv0
  rw [ht, wv_append, wv_cons, wv_cons, R.comm h0 h1 g1 g2, wv_add, wv_smul, wv_sum, smul_add]
  unfold swapT
  rw [List.map_cons, List.sum_cons]
  congr 1
  · simp only [sgn_append, wv_append, wv_cons, smul_smul]
    congr 1; ring
  · rw [List.map_flatMap]
    generalize comm1 S o1 o2 = L
    induction L with
    | nil => simp
    | cons x L ih =>
      obtain ⟨c, r, m⟩ := x
      rw [List.map_cons, List.sum_cons, smul_add, ih, List.flatMap_cons, List.sum_append]
      congr 1
      unfold cv
      dsimp only
      rcases h : r.op with _ | ⟨ty, a, b⟩
      · dsimp only
        split_ifs with hm
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, wv_smul, smul_smul,
            sgn_append, dlt_append, sgn_subL, dlt_subL,
            ev_mul, ev_smul, wv_append]
          congr 1; ring
        · simp [wv_zero]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, wv_smul, smul_smul, sgn_append,
          dlt_append, sgn_subL, dlt_subL,
            ev_mul, ev_smul, wv_append, wv_cons]
        congr 1; ring

/-- A word whose last operator is an annihilation operator has the value zero. -/
theorem getLast_sound {φ : ℕ → Ix 𝕀} {t : Term} {o : Op} (h : t.ops.getLast? = some o) (ho : 0 ≤ o.md) :
    R.tv0 φ t = 0 := by
  obtain ⟨pre, hpre⟩ : ∃ pre, t.ops = pre ++ [o] := List.getLast?_eq_some_iff.mp h
  unfold tv0
  rw [hpre, wv_append, wv_cons, wv_nil]
  have : R.opv φ o (vac (𝕜 := K)) = 0 := prod_vac_nonneg _ _ ho
  rw [this, wv_zero, smul_zero]

end Realization

variable {K M 𝕀 : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup M] [Module K M] [VertexSuperAlgebra K M]
  [Fintype 𝕀] [DecidableEq 𝕀]

/-- The possible values of the labels: the labels in `lab` have values of their sort, and the others the values given
by `ρ`. -/
def EnvSet (so : 𝕀 → ℕ) (lab : List (ℕ × ℕ)) (ρ : ℕ → Ix 𝕀) : Set (ℕ → Ix 𝕀) :=
  {φ | (∀ x ∈ lab, ∃ i, φ x.1 = .idx i ∧ so i = x.2) ∧ ∀ l, (∀ x ∈ lab, x.1 ≠ l) → φ l = ρ l}

omit [DecidableEq 𝕀] in
private theorem finite_Ix : Finite (Ix 𝕀) := by
  refine Finite.of_surjective (fun x : Option (Option 𝕀) => match x with
    | none => (.none : Ix 𝕀)
    | some none => .unit
    | some (some i) => .idx i) fun x => ?_
  cases x with
  | none => exact ⟨none, rfl⟩
  | unit => exact ⟨some none, rfl⟩
  | idx i => exact ⟨some (some i), rfl⟩

omit [DecidableEq 𝕀] in
/-- There are finitely many possible values of the labels. -/
theorem finite_EnvSet (so : 𝕀 → ℕ) (lab : List (ℕ × ℕ)) (ρ : ℕ → Ix 𝕀) : (EnvSet so lab ρ).Finite := by
  have := finite_Ix (𝕀 := 𝕀)
  let T := (lab.map Prod.fst).toFinset
  refine Set.Finite.of_finite_image (f := fun φ => fun x : T => φ x) (Set.toFinite _) fun φ hφ ψ hψ h => ?_
  funext l
  by_cases hl : l ∈ T
  · exact congrFun h ⟨l, hl⟩
  · have h2 : ∀ x ∈ lab, x.1 ≠ l := fun x hx e => hl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, e⟩))
    rw [hφ.2 l h2, hψ.2 l h2]

/-- The finite set of the possible values of the labels. -/
noncomputable def Env (so : 𝕀 → ℕ) (lab : List (ℕ × ℕ)) (ρ : ℕ → Ix 𝕀) : Finset (ℕ → Ix 𝕀) :=
  (finite_EnvSet so lab ρ).toFinset

omit [DecidableEq 𝕀] in
/-- The definition of `Env`. -/
theorem mem_Env {so : 𝕀 → ℕ} {lab : List (ℕ × ℕ)} {ρ φ : ℕ → Ix 𝕀} : φ ∈ Env so lab ρ ↔
    (∀ x ∈ lab, ∃ i, φ x.1 = .idx i ∧ so i = x.2) ∧ ∀ l, (∀ x ∈ lab, x.1 ≠ l) → φ l = ρ l := by
  rw [Env, Set.Finite.mem_toFinset]; rfl

omit [DecidableEq 𝕀] in
/-- `Env` depends only on the set of bound labels. -/
theorem Env_congr {so : 𝕀 → ℕ} {lab lab' : List (ℕ × ℕ)} (h : ∀ x, x ∈ lab ↔ x ∈ lab') (ρ : ℕ → Ix 𝕀) :
    Env so lab ρ = Env so lab' ρ := by
  ext φ; rw [mem_Env, mem_Env]; simp only [h]

/-- The free labels in the list `ctx` have values of their sort, and the labels `0`, `1` have their fixed meaning. -/
def Fits (so : 𝕀 → ℕ) (ctx : List (ℕ × ℕ)) (ρ : ℕ → Ix 𝕀) : Prop :=
  ρ 0 = .none ∧ ρ 1 = .unit ∧ ∀ x ∈ ctx, ∃ i, ρ x.1 = .idx i ∧ so i = x.2

omit [Fintype 𝕀] [DecidableEq 𝕀] in
/-- The label `x` of the sort `s` is added to the free labels. -/
theorem Fits.update {so : 𝕀 → ℕ} {ctx : List (ℕ × ℕ)} {ρ : ℕ → Ix 𝕀} (hρ : Fits so ctx ρ) {x s : ℕ} (hx : 2 ≤ x)
    (h : ∀ y ∈ ctx, y.1 ≠ x) {i : 𝕀} (hi : so i = s) : Fits so ((x, s) :: ctx) (Function.update ρ x (.idx i)) := by
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hρ.1
  · rw [Function.update_of_ne (by omega)]; exact hρ.2.1
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨i, Function.update_self .., hi⟩
    · rw [Function.update_of_ne (h y hy)]; exact hρ.2.2 y hy

/-- A label for which `srtOf` finds a sort occurs in the list. -/
theorem srtOf_mem {L : List (ℕ × ℕ)} {x s : ℕ} (h : srtOf L x = some s) : (x, s) ∈ L := by
  induction L with
  | nil => simp [srtOf] at h
  | cons y L ih =>
    unfold srtOf at h
    split_ifs at h with e
    · obtain ⟨a, b⟩ := y
      simp only at e h
      simp at h
      subst e; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

omit [Fintype 𝕀] [DecidableEq 𝕀] in
/-- A label with a sort is a bound label, or it is not bound and occurs in the second list. -/
theorem srtOf_append {L ctx : List (ℕ × ℕ)} {x s : ℕ} (h : srtOf (L ++ ctx) x = some s) :
    (x, s) ∈ L ∨ ((∀ y ∈ L, y.1 ≠ x) ∧ (x, s) ∈ ctx) := by
  induction L with
  | nil => exact Or.inr ⟨by simp, srtOf_mem h⟩
  | cons y L ih =>
    rw [List.cons_append] at h
    unfold srtOf at h
    split_ifs at h with e
    · obtain ⟨a, b⟩ := y
      simp only at e h
      simp at h
      subst e; subst h; exact Or.inl List.mem_cons_self
    · rcases ih h with h2 | ⟨h2, h3⟩
      · exact Or.inl (List.mem_cons_of_mem _ h2)
      · exact Or.inr ⟨fun z hz => (List.mem_cons.mp hz).elim (fun e2 => e2 ▸ e) (h2 z), h3⟩

omit [DecidableEq 𝕀] in
/-- A label with a sort has as its value an index of this sort. -/
theorem value_of_srtOf {so : 𝕀 → ℕ} {lab ctx : List (ℕ × ℕ)} {ρ φ : ℕ → Ix 𝕀} (hφ : φ ∈ Env so lab ρ)
    (hρ : Fits so ctx ρ) {x s : ℕ} (h : srtOf (lab ++ ctx) x = some s) : ∃ i, φ x = .idx i ∧ so i = s := by
  rw [mem_Env] at hφ
  rcases srtOf_append h with h | ⟨h1, h2⟩
  · exact hφ.1 _ h
  · rw [hφ.2 x h1]; exact hρ.2.2 _ h2

/-- The bound labels are different from each other and from `0`, `1`. -/
def LabOK (lab : List (ℕ × ℕ)) : Prop := (lab.map Prod.fst).Nodup ∧ ∀ x ∈ lab, 2 ≤ x.1

/-- The test `labOK` decides `LabOK`. -/
theorem labOK_iff {t : Term} : labOK t = true ↔ LabOK t.lab := by
  unfold labOK LabOK; simp

omit [DecidableEq 𝕀] in
/-- The labels `0` and `1` keep their fixed meaning. -/
theorem env_zero_one {so : 𝕀 → ℕ} {lab ctx : List (ℕ × ℕ)} (hl : LabOK lab) {ρ φ : ℕ → Ix 𝕀}
    (hφ : φ ∈ Env so lab ρ) (hρ : Fits so ctx ρ) : φ 0 = .none ∧ φ 1 = .unit := by
  rw [mem_Env] at hφ
  constructor
  · rw [hφ.2 0 fun x hx e => by have := hl.2 x hx; omega]; exact hρ.1
  · rw [hφ.2 1 fun x hx e => by have := hl.2 x hx; omega]; exact hρ.2.1

/-- A label occurs only once in a list of different labels, so its sort is unique. -/
theorem nodup_unique {lab : List (ℕ × ℕ)} (h : (lab.map Prod.fst).Nodup) {x s s' : ℕ} (h1 : (x, s) ∈ lab)
    (h2 : (x, s') ∈ lab) : s = s' := by
  induction lab with
  | nil => simp at h1
  | cons y lab ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · rw [← e1] at e2; exact (congrArg Prod.snd e2).symm
    · exact absurd (List.mem_map.mpr ⟨_, h2, rfl⟩) (e1 ▸ h.1)
    · exact absurd (List.mem_map.mpr ⟨_, h1, rfl⟩) (e2 ▸ h.1)
    · exact ih h.2 h1 h2

variable {S : Sig} (R : Realization S K M 𝕀)

namespace Realization

/-- **The value of a term**: the sum over the values of the bound labels. -/
noncomputable def tv (ρ : ℕ → Ix 𝕀) (t : Term) : M := ∑ φ ∈ Env R.so t.lab ρ, R.tv0 φ t

/-- The value of a sum of terms. -/
noncomputable def tvs (ρ : ℕ → Ix 𝕀) (L : List Term) : M := (L.map (R.tv ρ)).sum

/-- The empty sum is zero. -/
@[simp] theorem tvs_nil (ρ : ℕ → Ix 𝕀) : R.tvs ρ [] = 0 := rfl

/-- The value of a longer sum. -/
@[simp] theorem tvs_cons (ρ : ℕ → Ix 𝕀) (t : Term) (L : List Term) : R.tvs ρ (t :: L) = R.tv ρ t + R.tvs ρ L :=
    by simp [tvs]

/-- The value of the sum of two lists. -/
theorem tvs_append (ρ : ℕ → Ix 𝕀) (L L' : List Term) : R.tvs ρ (L ++ L') = R.tvs ρ L + R.tvs ρ L' := by simp [tvs]

/-- The test `okOp` implies that the labels have possible values. -/
theorem good_of_okOp {lab ctx : List (ℕ × ℕ)} {ρ φ : ℕ → Ix 𝕀} (hl : LabOK lab) (hφ : φ ∈ Env R.so lab ρ)
    (hρ : Fits R.so ctx ρ) {o : Op} (h : okOp S (lab ++ ctx) o = true) : R.Good φ o := by
  unfold okOp at h
  rw [Bool.and_eq_true] at h
  have h0 := (env_zero_one hl hφ hρ).1
  have key : ∀ s x : ℕ, (if s = 0 then decide (x = 0) else decide (srtOf (lab ++ ctx) x = some s)) = true →
      GoodIx R.so s (φ x) := by
    intro s x hx
    unfold GoodIx
    split_ifs with hs
    · rw [ite_eq_left hs] at hx
      rw [of_decide_eq_true hx, h0]
    · rw [ite_eq_right hs] at hx
      exact value_of_srtOf hφ hρ (of_decide_eq_true hx)
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · have := h.1
    split_ifs at this ⊢ <;> simpa using this
  · have := h.2
    split_ifs at this ⊢ <;> simpa using this

private theorem wv_congr {φ ψ : ℕ → Ix 𝕀} {A : List Op} (h : ∀ o ∈ A, φ o.l = ψ o.l ∧ φ o.r = ψ o.r) (v : M) :
    R.wv φ A v = R.wv ψ A v := by
  induction A with
  | nil => rfl
  | cons o A ih =>
    rw [wv_cons, wv_cons, ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')]
    unfold opv
    rw [(h o List.mem_cons_self).1, (h o List.mem_cons_self).2]

/-- The value of a term depends only on the values of the labels that occur in it. -/
theorem tv0_congr {φ ψ : ℕ → Ix 𝕀} {t : Term} (h : ∀ l ∈ used t, φ l = ψ l) : R.tv0 φ t = R.tv0 ψ t := by
  unfold used at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold tv0
  rw [sgn_congr fun x hx => ⟨h _ (Or.inl (Or.inl ⟨x, hx, Or.inl rfl⟩)), h _ (Or.inl (Or.inl ⟨x, hx, Or.inr rfl⟩))⟩,
    dlt_congr fun x hx => ⟨h _ (Or.inl (Or.inr ⟨x, hx, Or.inl rfl⟩)), h _ (Or.inl (Or.inr ⟨x, hx, Or.inr rfl⟩))⟩,
    R.wv_congr fun o ho => ⟨h _ (Or.inr ⟨o, ho, Or.inl rfl⟩), h _ (Or.inr ⟨o, ho, Or.inr rfl⟩)⟩]

end Realization

end VertexAlgebraTools.IndexCalculus
