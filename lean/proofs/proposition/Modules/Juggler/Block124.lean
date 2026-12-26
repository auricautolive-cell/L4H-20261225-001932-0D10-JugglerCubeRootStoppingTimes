import Juggler.Descent

namespace Juggler.Block124

private theorem checked1 : oddBlock 11 1015809 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1017857 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1019905 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1021953 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1015809 ≤ i) (hi : i < 1024001) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1019905
  ·
    by_cases cut1_2 : i < 1017857
    ·
      exact oddBlockSound 11 1015809 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1017857 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1021953
    ·
      exact oddBlockSound 11 1019905 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1021953 checked4 i (by omega) (by omega)

end Juggler.Block124
