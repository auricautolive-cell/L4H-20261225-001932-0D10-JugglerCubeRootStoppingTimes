import Juggler.Descent

namespace Juggler.Block472

private theorem checked1 : oddBlock 11 3866625 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3868673 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3870721 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3872769 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3866625 ≤ i) (hi : i < 3874817) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3870721
  ·
    by_cases cut1_2 : i < 3868673
    ·
      exact oddBlockSound 11 3866625 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3868673 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3872769
    ·
      exact oddBlockSound 11 3870721 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3872769 checked4 i (by omega) (by omega)

end Juggler.Block472
