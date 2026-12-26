import Juggler.Descent

namespace Juggler.Block239

private theorem checked1 : oddBlock 11 1957889 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1959937 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1961985 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1964033 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1957889 ≤ i) (hi : i < 1966081) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1961985
  ·
    by_cases cut1_2 : i < 1959937
    ·
      exact oddBlockSound 11 1957889 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1959937 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1964033
    ·
      exact oddBlockSound 11 1961985 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1964033 checked4 i (by omega) (by omega)

end Juggler.Block239
