import Juggler.Descent

namespace Juggler.Block113

private theorem checked1 : oddBlock 11 925697 = true := by decide +kernel
private theorem checked2 : oddBlock 11 927745 = true := by decide +kernel
private theorem checked3 : oddBlock 11 929793 = true := by decide +kernel
private theorem checked4 : oddBlock 11 931841 = true := by decide +kernel

theorem covered (i : Nat) (lo : 925697 ≤ i) (hi : i < 933889) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 929793
  ·
    by_cases cut1_2 : i < 927745
    ·
      exact oddBlockSound 11 925697 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 927745 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 931841
    ·
      exact oddBlockSound 11 929793 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 931841 checked4 i (by omega) (by omega)

end Juggler.Block113
