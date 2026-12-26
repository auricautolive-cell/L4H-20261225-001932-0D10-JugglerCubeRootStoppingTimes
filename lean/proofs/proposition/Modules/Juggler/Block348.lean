import Juggler.Descent

namespace Juggler.Block348

private theorem checked1 : oddBlock 11 2850817 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2852865 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2854913 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2856961 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2850817 ≤ i) (hi : i < 2859009) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2854913
  ·
    by_cases cut1_2 : i < 2852865
    ·
      exact oddBlockSound 11 2850817 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2852865 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2856961
    ·
      exact oddBlockSound 11 2854913 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2856961 checked4 i (by omega) (by omega)

end Juggler.Block348
