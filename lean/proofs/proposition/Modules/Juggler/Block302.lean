import Juggler.Descent

namespace Juggler.Block302

private theorem checked1 : oddBlock 11 2473985 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2476033 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2478081 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2480129 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2473985 ≤ i) (hi : i < 2482177) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2478081
  ·
    by_cases cut1_2 : i < 2476033
    ·
      exact oddBlockSound 11 2473985 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2476033 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2480129
    ·
      exact oddBlockSound 11 2478081 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2480129 checked4 i (by omega) (by omega)

end Juggler.Block302
