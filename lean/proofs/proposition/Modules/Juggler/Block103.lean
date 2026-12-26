import Juggler.Descent

namespace Juggler.Block103

private theorem checked1 : oddBlock 11 843777 = true := by decide +kernel
private theorem checked2 : oddBlock 11 845825 = true := by decide +kernel
private theorem checked3 : oddBlock 11 847873 = true := by decide +kernel
private theorem checked4 : oddBlock 11 849921 = true := by decide +kernel

theorem covered (i : Nat) (lo : 843777 ≤ i) (hi : i < 851969) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 847873
  ·
    by_cases cut1_2 : i < 845825
    ·
      exact oddBlockSound 11 843777 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 845825 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 849921
    ·
      exact oddBlockSound 11 847873 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 849921 checked4 i (by omega) (by omega)

end Juggler.Block103
