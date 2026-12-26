import Juggler.Descent

namespace Juggler.Block048

private theorem checked1 : oddBlock 11 393217 = true := by decide +kernel
private theorem checked2 : oddBlock 11 395265 = true := by decide +kernel
private theorem checked3 : oddBlock 11 397313 = true := by decide +kernel
private theorem checked4 : oddBlock 11 399361 = true := by decide +kernel

theorem covered (i : Nat) (lo : 393217 ≤ i) (hi : i < 401409) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 397313
  ·
    by_cases cut1_2 : i < 395265
    ·
      exact oddBlockSound 11 393217 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 395265 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 399361
    ·
      exact oddBlockSound 11 397313 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 399361 checked4 i (by omega) (by omega)

end Juggler.Block048
