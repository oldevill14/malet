# สุ่มอาหาร: แอปและเว็บ

เขียนโดย AI สามตัวที่ไม่เคยเห็นภาษานี้ อ่านแค่คู่มือ `docs/05-manual.md` และแบ่งงานกันด้วยชื่อกับชนิดที่ `menu.mlt` ส่งออก

- `menu.mlt` อาหาร 56 จาน และการสุ่มที่ทุกจานมีโอกาสเท่ากัน ราคาและความเผ็ดเป็นค่าประมาณ
- `app.mlt` แอปในหน้าต่างคำสั่ง บอกว่าอยากกินอะไรเป็นคำไทย
- `web.mlt` เว็บหน้าเดียว ไม่ใช้สคริปต์

ทั้งสองตัวจำที่สุ่มไว้แม้ปิดกลางทาง และไม่ให้จานเดิมสองครั้งติดกันเมื่อยังมีจานอื่น

สร้างตัวแปลก่อน จากโฟลเดอร์รากของโปรเจกต์ บน macOS ARM64 ใช้เวลาไม่กี่วินาที:

```sh
(cd seed && ./build.sh seed06)
seed/seed06 < compiler/boot.mlt && mv out boot     # เมล็ดแปลตัวแปลรุ่นตั้งต้น
./boot < compiler/compiler.mlt > mc && chmod +x mc   # รุ่นตั้งต้นแปลตัวแปล
./mc < tools/join-joined.mlt > join && chmod +x join # เครื่องมือรวมไฟล์
```

แล้วรวมไฟล์ แปล และใช้ ไม่ต้องมีไพธอน:

```sh
./join --grant root=. --grant out=term --grant start=examples/food/app --log /tmp/join.log > app.mlt
./mc < app.mlt > app && chmod +x app
mkdir data
./app --grant me=term --grant db=data/journal --grant t=clock --grant dice=random --grant by=me

./join --grant root=. --grant out=term --grant start=examples/food/web --log /tmp/join.log > web.mlt
./mc < web.mlt > web && chmod +x web
./web --grant db=data/web --grant dice=random --grant g=gate --grant out=8080
```

ไม่มีตัวแปลก็รันได้ทั้งคู่ ใช้ `python3 core/ref.py` แทน `./app` หรือ `./web` แล้วเติมชื่อไฟล์ `app.mlt` หรือ `web.mlt` ไว้ท้ายสุด

แอปบอกคำตอบก่อนสมุดบันทึกลงเครื่อง ถ้าจบด้วยรหัส 2 กับข้อความ `cut off` แปลว่าจานนั้นไม่ถูกจำ
