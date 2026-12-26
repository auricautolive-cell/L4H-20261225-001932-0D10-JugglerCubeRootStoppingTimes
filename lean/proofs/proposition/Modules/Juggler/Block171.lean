import Juggler.Descent

namespace Juggler.Block171

private theorem checked1 : oddBlock 11 1400833 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1402881 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1404929 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1406977 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1400833 ≤ i) (hi : i < 1409025) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1404929
  ·
    by_cases cut1_2 : i < 1402881
    ·
      exact oddBlockSound 11 1400833 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1402881 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1406977
    ·
      exact oddBlockSound 11 1404929 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1406977 checked4 i (by omega) (by omega)

end Juggler.Block171
