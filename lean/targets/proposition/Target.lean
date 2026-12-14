import Mathlib

universe u v w

-- He and Tubbenhauer, Conjecture 3A.2.
def wishpool_target_prop : Prop :=
  ∀ (k : Type u) (M : Type v) (V : Type w)
    [Field k] [IsAlgClosed k] [Monoid M] [Finite M]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k M V),
    (∀ m : M, ρ m = 1 → m = 1) →
      ∃ n : ℕ,
        let A : Representation k M (TensorPower k n V) :=
          { toFun := fun m => PiTensorProduct.map (fun _ : Fin n => ρ m)
            map_one' := by
              change PiTensorProduct.map (fun _ : Fin n => ρ 1) = 1
              simp only [map_one, PiTensorProduct.map_one]
            map_mul' := by
              intro g h
              change PiTensorProduct.map (fun _ : Fin n => ρ (g * h)) =
                PiTensorProduct.map (fun _ : Fin n => ρ g) *
                PiTensorProduct.map (fun _ : Fin n => ρ h)
              simp only [map_mul]
              exact PiTensorProduct.map_mul (fun _ : Fin n => ρ g) (fun _ : Fin n => ρ h) }
        ∃ (L C : Submodule k (TensorPower k n V)) (hL : ∀ m : M, L ≤ L.comap (A m)),
          L ≠ ⊥ ∧ IsCompl L C ∧ (∀ m : M, C ≤ C.comap (A m)) ∧
            ∃ W : Representation k Mˣ L,
              (A.subrepresentation L hL).comp (Units.coeHom M) = W ∧
                (∀ m : M, ¬ IsUnit m → A.subrepresentation L hL m = 0)
