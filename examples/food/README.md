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
```

แล้วแปลและใช้:

```sh
python3 core/ref.py --root . examples/food/app > app.mlt
./mc < app.mlt > app && chmod +x app
mkdir data
echo "ข้าว 60 ไม่เผ็ด" | EAT=./app DATA=data sh examples/food/eat.sh

python3 core/ref.py --root . examples/food/web > web.mlt
./mc < web.mlt > web && chmod +x web
./web --grant db=data/web --grant dice=random --grant g=gate --grant out=8080
```

ไม่มีตัวแปลก็รันเว็บได้: `python3 core/ref.py --grant db=data/web --grant dice=random --grant g=gate --grant out=8080 web.mlt`

`main` ที่ใช้เวลา ค่าสุ่ม หรือสมุดบันทึก ยังรับข้อความทางช่องปกติไม่ได้ `eat.sh` จึงส่งข้อความผ่านไฟล์
