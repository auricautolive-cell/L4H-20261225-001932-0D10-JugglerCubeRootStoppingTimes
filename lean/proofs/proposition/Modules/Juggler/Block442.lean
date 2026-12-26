import Juggler.Descent

namespace Juggler.Block442

private theorem checked1 : oddBlock 11 3620865 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3622913 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3624961 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3627009 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3620865 ≤ i) (hi : i < 3629057) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3624961
  ·
    by_cases cut1_2 : i < 3622913
    ·
      exact oddBlockSound 11 3620865 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3622913 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3627009
    ·
      exact oddBlockSound 11 3624961 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3627009 checked4 i (by omega) (by omega)

end Juggler.Block442
