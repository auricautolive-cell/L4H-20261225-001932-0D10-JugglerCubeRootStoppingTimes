import Juggler.Descent

namespace Juggler.Block062

private theorem checked1 : oddBlock 11 507905 = true := by decide +kernel
private theorem checked2 : oddBlock 11 509953 = true := by decide +kernel
private theorem checked3 : oddBlock 11 512001 = true := by decide +kernel
private theorem checked4 : oddBlock 11 514049 = true := by decide +kernel

theorem covered (i : Nat) (lo : 507905 ≤ i) (hi : i < 516097) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 512001
  ·
    by_cases cut1_2 : i < 509953
    ·
      exact oddBlockSound 11 507905 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 509953 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 514049
    ·
      exact oddBlockSound 11 512001 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 514049 checked4 i (by omega) (by omega)

end Juggler.Block062
