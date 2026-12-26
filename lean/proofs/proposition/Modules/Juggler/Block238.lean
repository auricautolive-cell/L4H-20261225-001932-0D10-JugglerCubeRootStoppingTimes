import Juggler.Descent

namespace Juggler.Block238

private theorem checked1 : oddBlock 11 1949697 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1951745 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1953793 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1955841 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1949697 ≤ i) (hi : i < 1957889) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1953793
  ·
    by_cases cut1_2 : i < 1951745
    ·
      exact oddBlockSound 11 1949697 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1951745 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1955841
    ·
      exact oddBlockSound 11 1953793 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1955841 checked4 i (by omega) (by omega)

end Juggler.Block238
