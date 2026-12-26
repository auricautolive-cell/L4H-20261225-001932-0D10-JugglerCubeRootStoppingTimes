import Juggler.Descent

namespace Juggler.Block453

private theorem checked1 : oddBlock 11 3710977 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3713025 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3715073 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3717121 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3710977 ≤ i) (hi : i < 3719169) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3715073
  ·
    by_cases cut1_2 : i < 3713025
    ·
      exact oddBlockSound 11 3710977 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3713025 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3717121
    ·
      exact oddBlockSound 11 3715073 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3717121 checked4 i (by omega) (by omega)

end Juggler.Block453
