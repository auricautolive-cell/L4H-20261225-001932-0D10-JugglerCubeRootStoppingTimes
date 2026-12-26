import Juggler.Descent

namespace Juggler.Block129

private theorem checked1 : oddBlock 11 1056769 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1058817 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1060865 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1062913 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1056769 ≤ i) (hi : i < 1064961) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1060865
  ·
    by_cases cut1_2 : i < 1058817
    ·
      exact oddBlockSound 11 1056769 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1058817 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1062913
    ·
      exact oddBlockSound 11 1060865 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1062913 checked4 i (by omega) (by omega)

end Juggler.Block129
