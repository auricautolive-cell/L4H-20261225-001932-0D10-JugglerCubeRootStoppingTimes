import Juggler.Descent

namespace Juggler.Block041

private theorem checked1 : oddBlock 11 335873 = true := by decide +kernel
private theorem checked2 : oddBlock 11 337921 = true := by decide +kernel
private theorem checked3 : oddBlock 11 339969 = true := by decide +kernel
private theorem checked4 : oddBlock 11 342017 = true := by decide +kernel

theorem covered (i : Nat) (lo : 335873 ≤ i) (hi : i < 344065) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 339969
  ·
    by_cases cut1_2 : i < 337921
    ·
      exact oddBlockSound 11 335873 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 337921 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 342017
    ·
      exact oddBlockSound 11 339969 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 342017 checked4 i (by omega) (by omega)

end Juggler.Block041
