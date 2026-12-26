import Juggler.Descent

namespace Juggler.Block392

private theorem checked1 : oddBlock 11 3211265 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3213313 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3215361 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3217409 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3211265 ≤ i) (hi : i < 3219457) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3215361
  ·
    by_cases cut1_2 : i < 3213313
    ·
      exact oddBlockSound 11 3211265 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3213313 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3217409
    ·
      exact oddBlockSound 11 3215361 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3217409 checked4 i (by omega) (by omega)

end Juggler.Block392
