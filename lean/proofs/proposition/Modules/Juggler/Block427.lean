import Juggler.Descent

namespace Juggler.Block427

private theorem checked1 : oddBlock 11 3497985 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3500033 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3502081 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3504129 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3497985 ≤ i) (hi : i < 3506177) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3502081
  ·
    by_cases cut1_2 : i < 3500033
    ·
      exact oddBlockSound 11 3497985 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3500033 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3504129
    ·
      exact oddBlockSound 11 3502081 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3504129 checked4 i (by omega) (by omega)

end Juggler.Block427
